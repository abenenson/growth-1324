"""The prices of all pairs of the 2,400 sources, and the small tables that the tests of these prices read.

A part of a source is a beginning whose last letter is its length, or the empty label. The line of a source lists its
parts, each with the path weight W of the letters after it. The empty part counts the letters without the first one.
With the root r and the growth g of the chart T,

    alpha(a) = T(a, empty) / (g - r)
    W(b)     = 1 + sum over k from 1 to the length of b of alpha(block of b at k) * W(ending of b after k)

Let a' be the label a without its first letter, clipped. The gain of a part is alpha(a) - alpha(a'), and the mixed term
of two parts is

    e(a, b) = [ T(a, b) + T(a', b') - T(a', b) - T(a, b') ] / (g - r) + gain(a) * gain(b)

An empty label has no a'. Then these terms are missing, and its gain is alpha. The price of the sources p and q is the
sum of W * W * e over their parts. All numbers are lower bounds in units of 10^-24: T, alpha and W with a plus sign are
lower ends, those with a minus sign upper ends, each difference stops at zero and each quotient is rounded. The price is
first summed over the parts of p, then over those of q, and has 16 decimal digits.

This file knows no path and compares no hash. The chart comes from `chart.py`, the marks of the sources from `lower.py`.
"""

import struct
from functools import lru_cache
from itertools import islice
from math import sumprod

UNIT = 10 ** 24
SOURCES, PARTS, LANES = 2400, 2475, 2496
RECORDS = 3072                                   # records of 32 prices in a file
ALL_RECORDS = -(-SOURCES * (SOURCES + 1) // 64)  # there is a price for each pair j <= i
PAGE = 64                                        # sources in a record of partners, lanes in a page


class BadInput(Exception):
    """An input has the wrong form, or a computed number leaves its field."""


class Prices:
    def __init__(self, module, chart):
        self.chart = chart
        columns = range(len(chart.columns))
        self.divisor = module.GROWTH - chart.root[0]
        low = [chart.zero[0][i] * UNIT // self.divisor for i in chart.axis]
        high = [-(-chart.zero[1][i] * UNIT // (module.GROWTH - chart.root[1])) for i in chart.axis]
        weight = [0 for _ in columns]
        for j in chart.order:
            weight[j] = UNIT + sum(low[b] * weight[e] for b, e in zip(chart.block[j][1:], chart.after[j][1:])) // UNIT
        column = {b: j for j, b in enumerate(chart.columns)}
        number, self.lines, self.seen = {}, [], []
        for a in chart.sources:
            ends = chart.after[column[a]]
            stops = [k for k in range(len(a) + 1) if k == 0 or a[k - 1] == k]
            places = tuple(number.setdefault(column[a[:k]], len(number)) for k in stops)
            self.lines.append((places, tuple(weight[ends[min(max(k, 1), len(a))]] for k in stops)))
            self.seen.append(len(number))
        self.place = list(number)
        if len(number) != PARTS or chart.columns[self.place[0]]:
            raise BadInput("lower-certificate: the sources have other parts")
        tails = [chart.after[j][1] for j in self.place[1:]]
        self.tail = [len(columns), *tails]
        self.gain = [low[self.place[0]]] + [max(low[j] - high[k], 0) for j, k in zip(self.place[1:], tails)]
        self.at, self.at_tail = module.picker(self.place), module.picker(tails)
        self.pick = [(weights, module.picker(places)) for places, weights in self.lines]

    def terms(self, u):
        """The mixed terms of part u with all parts."""
        chart = self.chart
        low, high = (chart.total(chart.axis[self.place[u]], end) for end in (0, 1))
        plus, minus = self.at(low), (0, *self.at_tail(high))
        plus_tail = minus_tail = (0,) * PARTS
        if u:
            low, high = (chart.total(chart.axis[self.tail[u]], end) for end in (0, 1))
            plus_tail, minus_tail = (0, *self.at_tail(low)), self.at(high)
        own, divisor = self.gain[u], self.divisor
        return [max(a + b - c - d, 0) * UNIT // divisor + own * gain // UNIT
                for a, b, c, d, gain in zip(plus, plus_tail, minus, minus_tail, self.gain)]

    def rows(self, first, last):
        """Yield for each source i in this range its prices with the sources 0 to i. The chart must be full."""
        terms = lru_cache(maxsize=512)(self.terms)
        for i in range(first, last):
            places, weights = self.lines[i]
            columns = islice(zip(*map(terms, places)), self.seen[i])
            sums = [sumprod(weights, column) // UNIT for column in columns]
            yield [sumprod(others, pick(sums)) // 10 ** 32 for others, pick in self.pick[:i + 1]]


@lru_cache(maxsize=1)
def all_quotes(module, certificate):
    """The prices of the pairs j <= i, row after row, 10 bytes each. The chart is dropped at the end."""
    chart = module.chart_of(certificate)
    chart.fill_before(len(chart.rows))
    prices = Prices(module, chart)
    found = b"".join([b"".join([x.to_bytes(10, "little") for x in row]) for row in prices.rows(0, SOURCES)])
    module.chart_of.cache_clear()
    return found


def quote_part(quotes, number):
    """The records of one file. Each has its number and then 32 prices. The last one is filled up with zeros."""
    return b"".join(k.to_bytes(8, "little") + quotes[320 * k:320 * (k + 1)].ljust(320, b"\0")
                    for k in range(RECORDS * number, min(RECORDS * (number + 1), ALL_RECORDS)))


def line_record(number, line):
    """A record of 224 bytes: its number, and from the lowest bit the number of parts in 8 bits, and for each part its
    number in 12 bits and its weight in 104."""
    places, weights = line
    word = len(places)
    for k, (place, weight) in enumerate(zip(places, weights)):
        word |= (place | weight << 12) << 8 + 116 * k
    return number.to_bytes(8, "little") + word.to_bytes(216, "little")


def part_records(prices):
    """Two records. The first has for each part its column and the column of its tail, 12 bits each, the second its gain
    in 104 bits. The lanes after the last part name the column 2498, which does not exist, as the tail of the empty part
    does."""
    fill = LANES - PARTS
    none = len(prices.chart.columns)
    places = b"".join((a | b << 12).to_bytes(3, "little")
                      for a, b in zip(prices.place + fill * [none], prices.tail + fill * [none]))
    gains = b"".join(x.to_bytes(13, "little") for x in prices.gain + fill * [0])
    return bytes(8) + places.ljust(len(gains), b"\0") + (1).to_bytes(8, "little") + gains


def partners(marks):
    """Records of 64 sources: the number, 64 budgets, twice 64 coordinates plus 2^63, and 64 budgets that are cut to
    54 bits."""
    out = b""
    for k in range(0, SOURCES, PAGE):
        budgets, xs, ys = zip(*marks[k:k + PAGE])
        words = (*budgets, *(0,) * (PAGE - len(budgets)), *(x + 2 ** 63 for x in xs), *(0,) * (PAGE - len(xs)),
                 *(y + 2 ** 63 for y in ys), *(0,) * (PAGE - len(ys)))
        short = sum(min(b, 2 ** 54 - 1) << 54 * j for j, b in enumerate(budgets))
        out += struct.pack("<193Q", k // PAGE, *words) + short.to_bytes(432, "little")
    return out


def tight(base, k, factor, divisor):
    """An upper bound for (base / 2^24)^k * factor / divisor."""
    return base ** k * factor // (divisor << 24 * k) + 1


# Upper bounds for exp((a - 32)) * 2^88 and for exp(b / 256) * 2^54 / 96. The bases are the integers of the Lean test.
COARSE = [tight(45605779, a - 32, 2 ** 88, 1) if a >= 32 else tight(6172009, 32 - a, 2 ** 88, 1) for a in range(65)]
FINE = [tight(16842881, b, 2 ** 54, 96) for b in range(256)]


def grown(budget, score):
    """An upper bound for budget * 2^8 * exp(score / 10^16 - 32), as the bulk test of Lean computes it."""
    phase = (score * 2028240960365168 >> 64) + 1
    m = phase & 0xFFFFFFFF
    rest = (((5 * m + (16 << 40)) * m + (48 << 80)) * m + (96 << 120)) * m + (96 << 160)
    return (budget * COARSE[phase >> 40] * FINE[phase >> 32 & 255] * rest >> 294) + 1


def short_lists(quotes, marks):
    """The last page of a source i has the partners from the last multiple of 64 up to the end of its group of four.

    If i is not the last source of a full page, there is a record of 16 bytes: its number 38 * i + page, and a bit for
    each lane that needs the exact test. This is a lane that fails the bulk test, or whose budget or score is too large
    for its field.
    """
    out = b""
    for i in range(SOURCES):
        page, lane = divmod(i, PAGE)
        if lane == PAGE - 1:
            continue
        budget, x, y = marks[i]
        word = 0
        for k in range(lane // 4 * 4 + 4):
            j = PAGE * page + k
            top, low = max(i, j), min(i, j)
            at = 10 * (top * (top + 1) // 2 + low)
            quote = int.from_bytes(quotes[at:at + 10], "little")
            other, u, v = marks[j]
            score = max(x * u + y * v + 32 * 10 ** 16, 0)
            bulk = (other < 2 ** 54 and score < 2 ** 59
                    and budget * grown(other, score) <= quote * 10 ** 16 << 8)
            word |= (not bulk) << k
        out += struct.pack("<2Q", 38 * i + page, word)
    return out


def inputs(table):
    """The stored tables that this table is computed from."""
    return {"shards-partners": ("lower-certificate", "lower-settings"),
            "short-lists": ("lower-certificate", "lower-settings")}.get(table, ("lower-certificate",))


def sizes(table):
    """The sizes of all parts."""
    return TABLES[table]


def parts(table, tables, band, chart, lower):
    """Yield (number, bytes) for each part of the table whose number is in the range `band`.

    price-parts      the different parts of all sources in the order of their first use: columns and gains
    price-lines      for each source its parts and their weights
    shards-partners  for each source its budget and its coordinates
    quotes           the prices of all pairs j <= i, 32 in a record and 3,072 records in a file
    quotes-last      the number of the last record in each of these files
    short-lists      for the last page of each source the lanes that need the exact test
    """
    try:
        certificate = b"".join(tables["lower-certificate"])
        if table == "quotes-last":
            yield 0, struct.pack("<30Q", *(min(RECORDS * (k + 1), ALL_RECORDS) - 1 for k in range(30)))
        elif table in ("shards-partners", "short-lists"):
            marks = [row[1:] for row in lower.sources(tables)[0]]
            yield 0, (partners(marks) if table == "shards-partners"
                      else short_lists(all_quotes(chart, certificate), marks))
        elif table == "quotes":
            quotes = all_quotes(chart, certificate)
            for number in band:
                yield number, quote_part(quotes, number)
        else:
            prices = Prices(chart, chart.chart_of(certificate))
            yield 0, (part_records(prices) if table == "price-parts"
                      else b"".join(map(line_record, range(SOURCES), prices.lines)))
    except (chart.BadInput, lower.BadInput) as error:
        raise BadInput(str(error)) from error
    except (ValueError, TypeError, LookupError, ArithmeticError, struct.error) as error:
        raise BadInput(f"{table}: {type(error).__name__}: {error}") from error


TABLES = {
    "price-parts": [2 * (8 + 13 * LANES)], "price-lines": [224 * SOURCES],
    "shards-partners": [38 * (8 + 192 * 8 + 432)],
    "quotes": [328 * min(RECORDS, ALL_RECORDS - k) for k in range(0, ALL_RECORDS, RECORDS)], "quotes-last": [240],
    "short-lists": [16 * (SOURCES - SOURCES // PAGE)]}
