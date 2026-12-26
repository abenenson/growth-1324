"""The byte files of the finite half of the lower bound, computed from the ten files in data/lower-inputs.

The inputs are text. They name 60,000 labels in a fixed order, 2,400 sources and 80 sites. A label is a row
of the letters 0 to 9 and a to z, which stand for the numbers 0 to 35, and `-` is the empty label. Position k
of a label holds a number from 0 to k, and the last position holds its own number. A label that has a source
is a copy, or the seed if it is the empty label. docs/data-format.md describes every file.

Sites and sources give discounts. Discounts and the bounds in left.txt and right.txt give a lower and an
upper bill for each copy at each site. All other tables only rearrange numbers of the inputs. All arithmetic
is exact on integers, and each rounding is a floor or a ceiling that is written out.

This file knows no path and compares no hash. `scripts/generate` does both.
"""

import struct
from bisect import bisect_left
from functools import partial
from json import loads

LABELS, COPIES, SOURCES, SITES, RUNS = 60000, 59649, 2400, 80, 14743
UNIT = 10 ** 16                # the bills, budgets and bounds are integers over 10^16
LEAST_RATE = 13962428658110000
LETTERS = "0123456789abcdefghijklmnopqrstuvwxyz"
NO_SOURCE = 0xFFFF
MARK_BIAS, COLUMN_BIAS = 1 << 47, 1 << 63
LANE = "<" + "Q16x" * SITES    # one number of 64 bits for each site, in lanes of 192 bits
WORD = 24 * SITES              # bytes of all lanes
SPREAD = 104                   # place of the difference of the two bills in a lane

# The 64 copies of the sample page. The beginnings that their bills use are on the page too.
PAGE = """
1 02 12 003 013 023 103 123 0004 0014 0024 0134 0234 1014 1234 01345 02345 10145 12345 013456 023456 101456
123456 0134567 0234567 1014567 1234567 01345678 10145678 12345678 101456789 123456789 101456789a 123456789a
0134567801b 0234567012b 101456789ab 123456789ab 0134567801bc 0234567012bc 101456789abc 123456789abc
0123456089abd 0134567801bcd 0234567012bcd 101456789abcd 123456789012d 123456789abcd 0134567801bcde
0234567012bcde 101456789abcde 123456789012de 123456789abcde 0134567801bcdef 0234567012bcdef 101456789abcdef
123456789012def 0134567801bcdefg 0234567012bcdefg 101456789abcdefg 123456789012defg 0134567801bcdefgh
0234567012bcdefgh 123456789012defgh
""".split()


class BadInput(Exception):
    """An input has the wrong form, or a computed number leaves its field."""


def inputs(table):
    """The stored tables that this table is computed from."""
    return TABLES[table][0]


def sizes(table):
    """The sizes of all parts."""
    return TABLES[table][1]


def parts(table, tables, band):
    """Yield (number, bytes) for each part of the table whose number is in the range `band`.

    `tables` maps the names in `inputs(table)` to lists of parts.
    """
    try:
        yield from TABLES[table][2](tables, band)
    except (ValueError, TypeError, LookupError, OverflowError, struct.error) as error:
        raise BadInput(f"{table}: {type(error).__name__}: {error}") from error


# Labels and input files

def lines(tables, name, count):
    """The lines of an input, split at blanks. The empty label becomes an empty string."""
    rows = [line.split(" ") for line in b"".join(tables[name]).decode("ascii").splitlines()]
    if len(rows) != count:
        raise BadInput(f"{name}: expected {count} lines")
    for row in rows:
        if row[0] == "-":
            row[0] = ""
    return rows


def rows_of(tables, name, labels):
    """The lines of an input that must belong to these labels in this order."""
    rows = lines(tables, name, len(labels))
    if any(row[0] != label for row, label in zip(rows, labels)):
        raise BadInput(f"{name}: its labels are not the expected ones")
    return rows


def all_labels(tables):
    return [row[0] for row in lines(tables, "lower-order", LABELS)]


def key(label):
    """The label as a number in base 32 after a leading one."""
    number = 1
    for letter in label:
        number = 32 * number + int(letter, 36)
    return number


def mark(label):
    """The label as a number in base 32, one added to each position."""
    number = 0
    for letter in label:
        number = 32 * number + int(letter, 36) + 1
    return number


def tail(label):
    """The label without its first position. What then exceeds its position becomes equal to it."""
    return "".join(map(min, label[1:], LETTERS[1:]))


def paid_rows(tables, labels):
    """The seed and all copies in order: label, source, budget. The last entry of a line says whether it counts."""
    rows = [(row[0], int(row[1]), int(row[3])) for row in rows_of(tables, "lower-copies", labels) if row[4] == "1"]
    if len(rows) != COPIES + 1 or rows[0][0]:
        raise BadInput("lower-copies: expected the seed and then all copies")
    return rows


def sources(tables):
    """The label, budget and two coordinates of each source, and the power of the discounts.

    The certificate has an older budget for the seed. The one in the settings replaces it.
    """
    settings = loads(b"".join(tables["lower-settings"]))
    rows = [(row[0], int(row[1]), int(row[2]), int(row[3]))
            for row in lines(tables, "lower-certificate", 2 + SOURCES + LABELS)[2:2 + SOURCES]]
    if rows[0][0]:
        raise BadInput("lower-certificate: the first source is not the seed")
    rows[0] = ("", settings["seed_budget"], *rows[0][2:])
    return rows, settings["power"]


# Rates, kept sums and parents

def rates(tables, band):
    """Records of 200 bytes: number from one, key, five caps, ten rates, five upper rates, five floored caps.

    The upper rate at a depth is the largest rate of the label itself and of all labels that `tail` leads to it.
    Rates and floored caps are stored without their last four digits, which are zero.
    """
    labels = all_labels(tables)
    caps = list(map(int, lines(tables, "lower-certificate", 2 + SOURCES + LABELS)[1]))
    own = [list(map(int, row[1:])) for row in rows_of(tables, "lower-rates", labels)]
    upper = [list(map(max, row[::2], row[1::2])) for row in own]
    place = {label: i for i, label in enumerate(labels)}
    for i in range(LABELS - 1, 0, -1):
        above = place[tail(labels[i])]
        upper[above] = list(map(max, upper[above], upper[i]))

    def record(i):
        cap = caps[5 * i:5 * i + 5]
        floored = [cap[0] * 10 ** 9] + [max(x * 10 ** 9, LEAST_RATE) for x in cap[1:]]
        numbers = own[i] + upper[i] + floored
        if any(x % 10000 for x in numbers):
            raise BadInput("lower-rates: a rate does not end in four zeros")
        return struct.pack("<I16s5I20Q", i + 1, key(labels[i]).to_bytes(16, "little"), *cap,
                           *(x // 10000 for x in numbers))

    for number in band:
        yield number, b"".join(map(record, range(4096 * number, min(4096 * number + 4096, LABELS))))


def kept_sums(tables):
    return [int(row[1]) for row in rows_of(tables, "lower-keep", all_labels(tables))]


def kept(tables, band):
    """For each label its mark in 16 bytes and its kept sum."""
    for number in band:
        yield number, b"".join([mark(label).to_bytes(16, "little") + x.to_bytes(8, "little")
                                for label, x in zip(all_labels(tables), kept_sums(tables))])


def boxes(tables, band):
    """For each path sum its mark, both bounds and the mark of its tail."""
    for number in band:
        yield number, b"".join([
            mark(label).to_bytes(16, "little") + struct.pack("<2Q", int(low), int(high))
            + mark(tail(label)).to_bytes(16, "little")
            for label, low, high in lines(tables, "lower-runs", RUNS)])


def kept_pages(tables, band):
    """Pages of 64 kept sums, each after the number of its page. Zeros fill the last page."""
    sums = kept_sums(tables)
    sums += [0] * (-len(sums) % 64)
    for number in band:
        yield number, b"".join([struct.pack("<65Q", i // 64, *sums[i:i + 64]) for i in range(0, len(sums), 64)])


def parents(tables, band):
    """One byte for each of the first 626 labels: the place of the label without its last position but one."""
    labels = all_labels(tables)
    place = {label: i for i, label in enumerate(labels)}
    up = [0, 0] + [place[x[:-2] + LETTERS[len(x) - 1]] for x in labels[2:626]]
    for number in band:
        yield number, bytes(up).ljust(632, b"\0")


# Copies

def cells(tables):
    """The cells of all labels by kind: `seed`, `copy`, `skip` and `none`.

    A cell has 32 bytes: key, source, number of the list of cuts, factor, budget. Different lists of cuts are
    numbered in the order in which they first occur. A label of the kind `none` has no source and no list.
    """
    labels, numbers, found = all_labels(tables), {}, {}
    for gap, row in zip(rows_of(tables, "lower-gaps", labels), rows_of(tables, "lower-copies", labels)):
        source, number = NO_SOURCE, NO_SOURCE
        if gap[1] != "none":
            source, number = int(row[1]), numbers.setdefault(gap[4], len(numbers))
        found.setdefault(gap[1], []).append(
            struct.pack("<12s2H2Q", key(row[0]).to_bytes(12, "little"), source, number, int(row[2]), int(row[3])))
    if len(found["copy"]) != COPIES:
        raise BadInput("lower-gaps: wrong number of copies")
    return found


def copies(tables, band):
    """The cells of all copies, 512 in a part."""
    found = cells(tables)["copy"]
    for number in band:
        yield number, b"".join(found[512 * number:512 * number + 512])


def copy_pages(tables, band):
    """The cells of 4,096 copies in a part, in records of 512.

    A record starts with its number and is filled with zeros.
    """
    found = cells(tables)["copy"]
    for number in band:
        yield number, b"".join([(at // 512).to_bytes(8, "little") + b"".join(found[at:at + 512]).ljust(16384, b"\0")
                                for at in range(4096 * number, min(4096 * number + 4096, COPIES), 512)])


def some_cells(which, tables, band):
    """The last 512 copies, the last 4,096 copies, or six cells of the other kinds."""
    found = cells(tables)
    none = found["none"]
    chosen = {"page": found["copy"][-512:], "sample": found["copy"][-4096:],
              "rest": found["seed"] + found["skip"] + [none[0], none[174], none[-1]]}[which]
    for number in band:
        yield number, b"".join(chosen)


def source_cells(tables, band):
    """For each source its key in 12 bytes, its budget in 8 and its coordinates in 6 each, with 2^47 added."""
    for number in band:
        yield number, b"".join([
            key(label).to_bytes(12, "little") + budget.to_bytes(8, "little")
            + (x + MARK_BIAS).to_bytes(6, "little") + (y + MARK_BIAS).to_bytes(6, "little")
            for label, budget, x, y in sources(tables)[0]])


# Discounts. A source at a site has a point, an exponent and a discount.

def payoff(total, point):
    return 1000 * total * point - point ** 2 * (388800000000 - 2600000 * point + 125 * point ** 2) - 65 * 10 ** 15


def best(x, y, site):
    """The point from -7500 to 12500 with the greatest payoff, the least one on ties, and the exponent there.

    The payoff is a concave function of the point, so a binary search finds it.
    """
    total = 98197 * x + 18900 * y - 500000000000 * (site - 14)
    point = bisect_left(range(-7500, 12500), True,
                        key=lambda at: payoff(total, at + 1) <= payoff(total, at)) - 7500
    return point, (4956 * payoff(total, point) - 441 * 10 ** 20) // 236000000


def discount(exponent, power):
    """A lower bound of exp(z) over 10^16, where z is the exponent over 10^16.

    It is 1 + z / 2^power, squared `power` times. Every step is floored to 30 decimal places.
    """
    one = 10 ** 30
    value = one + exponent * one // (10 ** 16 * 2 ** power)
    for _ in range(power):
        value = value * value // one
    return value * UNIT // one


def discounts(rows, power, source):
    """The discounts of a source at all sites."""
    _, _, x, y = rows[source]
    return [discount(best(x, y, site)[1], power) for site in range(SITES)]


def discount_pages(tables, band):
    """512 sources in a part. A record is the number of the source and a lane for each site."""
    rows, power = sources(tables)
    for number in band:
        yield number, b"".join([source.to_bytes(8, "little") + struct.pack(LANE, *discounts(rows, power, source))
                                for source in range(512 * number, min(512 * number + 512, SOURCES))])


def source_columns(entry, tables, band):
    """The points (entry 0) or exponents (entry 1) of all sources at eight sites, one column after the other.

    Part b has the sites 4b to 4b+3 and 76-4b to 79-4b. Every number has 2^63 added.
    """
    rows, _ = sources(tables)
    for number in band:
        sites = [*range(4 * number, 4 * number + 4), *range(76 - 4 * number, 80 - 4 * number)]
        yield number, b"".join([(best(x, y, site)[entry] + COLUMN_BIAS).to_bytes(8, "little")
                                for site in sites for _, _, x, y in rows])


# Bills

def cuts(tables, rows, wanted):
    """The cuts of the wanted rows, as a dictionary: (row of the beginning, its length, left bound, right bound).

    A cut is the empty beginning, or a beginning that is a copy itself. `rows` are the paid rows.
    """
    place = {row[0]: i for i, row in enumerate(rows)}
    labels = [row[0] for row in rows[1:]]
    left, right = rows_of(tables, "lower-left", labels), rows_of(tables, "lower-right", labels)
    found = {0: []}
    for i in wanted:
        if i:
            label, low, high = labels[i - 1], left[i - 1][1:], right[i - 1][1:]
            ends = [k for k in range(len(label)) if k == 0 or label[k - 1] == LETTERS[k] and label[:k] in place]
            found[i] = [(place[label[:k]], k, int(a), int(b)) for k, a, b in zip(ends, low, high, strict=True)]
    return found


def lanes(number):
    """The numbers in the lanes. They must be below 2^128, and this also finds a lane that went below zero."""
    words = struct.unpack(f"<{3 * SITES}Q", number.to_bytes(WORD, "little"))
    if any(words[2::3]):
        raise BadInput("a bill is below zero or has more than 128 bits")
    return [low + (high << 64) for low, high in zip(words[::3], words[1::3])]


def join(numbers):
    return int.from_bytes(struct.pack(LANE, *numbers), "little")


def bills(tables, wanted):
    """Yield (row, lower bill, bytes) for the wanted paid rows, which must rise and contain their own cuts.

    lower = floor((discount * budget - sum over the cuts of upper bill * right bound) / 10^16)
    upper = ceiling((discount * budget - sum over the cuts of lower bill * left bound) / 10^16)

    One long number has a lane for each site, so one product acts on all sites. The bytes have the lower bill
    in the low 104 bits of a lane and the difference of the bills above it.
    """
    rows = paid_rows(tables, all_labels(tables))
    marks, power = sources(tables)
    cut = cuts(tables, rows, wanted)
    again = {at for found in cut.values() for at, *_ in found}
    fees, known = {}, {}
    for i in wanted:
        _, source, budget = rows[i]
        if source not in fees:
            fees[source] = join(discounts(marks, power, source))
        paid = fees[source] * budget
        most = sum([known[at][1] * right for at, _, _, right in cut[i]])
        least = sum([known[at][0] * left for at, _, left, _ in cut[i]])
        lower = [x // UNIT for x in lanes(paid - most)]
        upper = [-(-x // UNIT) for x in lanes(paid - least)]
        if not all(0 <= high - low < 1 << 52 for low, high in zip(lower, upper)):
            raise BadInput("the bills of a row are in the wrong order or too far apart")
        low, high = join(lower), join(upper)
        if i in again:
            known[i] = low, high
        yield i, lower, (low + (high - low << SPREAD)).to_bytes(WORD, "little")


def bill_files(tables, band):
    """The bills of 512 copies in a part, each after the number of the copy."""
    records = []
    for i, _, word in bills(tables, range(COPIES + 1)):
        if i:
            records.append((i - 1).to_bytes(8, "little") + word)
        if i % 512 == 0 and i or i == COPIES:
            number = (i - 1) // 512
            if number in band:
                yield number, b"".join(records)
            records = []


def cut_record(at, length, left, right):
    return struct.pack("<QI2H", left, right - left, at, length)


def cut_pages(tables, band):
    """The cuts of 4,096 copies in a part, in records of 128 copies, all filled with zeros to the longest one.

    A record is its number, four bytes for each copy, and its cuts of 16 bytes. The four bytes are the number of
    cuts and the place of the first one, counted in cuts from the end of the record number. A cut is its left
    bound, right less left bound, the number of the copy that is the beginning, and its length. The empty
    beginning has two zeros.
    """
    rows = paid_rows(tables, all_labels(tables))
    found = cuts(tables, rows, range(COPIES + 1))
    for number in band:
        pages = []
        for first in range(4096 * number, min(4096 * number + 4096, COPIES), 128):
            index, body = b"", b""
            for i in range(first, min(first + 128, COPIES)):
                index += struct.pack("<I", len(found[i + 1]) + (32 + len(body) // 16 << 8))
                body += b"".join([cut_record(max(at - 1, 0), *rest) for at, *rest in found[i + 1]])
            pages.append((first // 128).to_bytes(8, "little") + index.ljust(512, b"\0") + body)
        longest = max(map(len, pages))
        yield number, b"".join([page.ljust(longest, b"\0") for page in pages])


def sample_page(which, tables, band):
    """The files of the sample page. Its rows are numbered from zero in the order of `PAGE`.

    bills  the row number and the bills of each copy
    chain  for each site 10^16 plus the kept sum and the lower bill of the empty label
    cuts   the cuts of all copies, in the form of `cut_pages` with the rows of this page
    index  four bytes for each copy, as there, with places counted from zero
    rows   the cells of the copies
    seed   the bills of the seed
    """
    rows = paid_rows(tables, all_labels(tables))
    place = {row[0]: i for i, row in enumerate(rows)}
    chosen = [place[label] for label in PAGE]
    if which == "rows":
        found = cells(tables)["copy"]
        data = b"".join([found[i - 1] for i in chosen])
    elif which in ("cuts", "index"):
        on_page = {0: 0, **{i: number for number, i in enumerate(chosen)}}
        found, index, data = cuts(tables, rows, chosen), b"", b""
        for i in chosen:
            index += struct.pack("<I", len(found[i]) + (len(data) // 16 << 8))
            data += b"".join([cut_record(on_page[at], *rest) for at, *rest in found[i]])
        data = index if which == "index" else data
    elif which == "bills":
        data = b"".join([number.to_bytes(8, "little") + word
                         for number, (_, _, word) in enumerate(bills(tables, [0, *chosen]), -1) if number >= 0])
    else:
        (_, lower, word), = bills(tables, [0])
        data = word
        if which == "chain":
            own = kept_sums(tables)[0]
            data = b"".join([(UNIT + own + bill).to_bytes(8, "little") for bill in lower])
    for number in band:
        yield number, data


def cut_sizes(count, each, record):
    """The sizes of files that hold `each` records, the last one fewer."""
    return [record * min(each, count - at) for at in range(0, count, each)]


POINTS = ("lower-settings", "lower-certificate")
CELLS = ("lower-order", "lower-gaps", "lower-copies")
CUTS = ("lower-order", "lower-copies", "lower-left", "lower-right")
LONGEST = [9040, 10064, 8880, 11200, 12976, 11792, 13520, 14256, 13840, 15936, 17024, 17168, 19536, 22080, 28096]

TABLES = {                     # inputs, sizes of the parts, program
    "bill-discounts-discounts": (POINTS, cut_sizes(SOURCES, 512, 8 + WORD), discount_pages),
    "bill-page-bills": (CUTS + POINTS, [64 * (8 + WORD)], partial(sample_page, "bills")),
    "bill-page-chain": (CUTS + POINTS + ("lower-keep",), [8 * SITES], partial(sample_page, "chain")),
    "bill-page-cuts": (CUTS, [16 * 458], partial(sample_page, "cuts")),
    "bill-page-index": (CUTS, [4 * 64], partial(sample_page, "index")),
    "bill-page-rows": (CELLS, [32 * 64], partial(sample_page, "rows")),
    "bill-page-seed": (CUTS + POINTS, [WORD], partial(sample_page, "seed")),
    "bills-bills": (CUTS + POINTS, cut_sizes(COPIES, 512, 8 + WORD), bill_files),
    "bills-pages": (CUTS, [n * (8 + x) for n, x in zip([32] * 14 + [19], LONGEST)], cut_pages),
    "bills-rows": (CELLS, [16392 * -(-x // 512) for x in cut_sizes(COPIES, 4096, 1)], copy_pages),
    "copies": (CELLS, cut_sizes(COPIES, 512, 32), copies),
    "keep-store-boxes": (("lower-runs",), [48 * RUNS], boxes),
    "keep-store-kept": (("lower-order", "lower-keep"), [24 * LABELS], kept),
    "lanes-keep": (("lower-order", "lower-keep"), [520 * -(-LABELS // 64)], kept_pages),
    "lanes-ups": (("lower-order",), [632], parents),
    "rates": (("lower-order", "lower-certificate", "lower-rates"), cut_sizes(LABELS, 4096, 200), rates),
    "source-exponents-block": (POINTS, [64 * SOURCES] * 10, partial(source_columns, 1)),
    "source-points-block": (POINTS, [64 * SOURCES] * 10, partial(source_columns, 0)),
    "ticks-marks": (POINTS, [32 * SOURCES], source_cells),
    "ticks-page": (CELLS, [32 * 512], partial(some_cells, "page")),
    "ticks-rest": (CELLS, [32 * 6], partial(some_cells, "rest")),
    "ticks-sample": (CELLS, [32 * 4096], partial(some_cells, "sample")),
}
