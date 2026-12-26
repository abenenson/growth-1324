"""The packed columns that the payment tests read, computed from the features, the walks and the label rows.

A packed column is one long number with a lane for each of the 16,796 sites, the first site in the lowest
lane. All 160 columns are made of the 26 features of each site.

wide, thin   feature j of every site plus 2^42, in lanes of 480 and of 152 bits
psi          entry j of the free-gap row of every site plus 2^374, in lanes of 480 bits
label        the product of a label row with the features of every site, in lanes of 152 bits, no bias
ones         the number one in every lane, for both widths

All arithmetic is exact and nothing is rounded.

This file knows no path and compares no hash. `scripts/generate` does both.
"""

from operator import mul

SITES, FEATURES, LABELS, STEPS = 16796, 26, 80, 11
ONE = 1 << 30
FACTOR = ONE - 424128020
FEATURE_PARTS = (190650, 190650, 55396)
WALKS = 32768                  # records in the stored walk table. Those after the last site are not read
THIN, WIDE = 152, 480          # bits in a lane
BIAS, GAP_BIAS = 1 << 42, 1 << 374

TABLES = {                     # inputs, bits in a lane of each part
    "wide": (("features",), [WIDE] * FEATURES),
    "thin": (("features",), [THIN] * FEATURES),
    "psi": (("features", "u8-walks"), [WIDE] * FEATURES),
    "label": (("features", "label-rows"), [THIN] * LABELS),
    "ones": ((), [THIN, WIDE]),
}


class BadInput(Exception):
    """An input has the wrong form, or a computed number leaves its field."""


def inputs(table):
    """The stored tables that this table is computed from."""
    return TABLES[table][0]


def size(lane):
    """Bytes of a column: its lanes, filled up with zeros to whole words of 64 bits."""
    return -(-lane * SITES // 64) * 8


def sizes(table):
    return [size(lane) for lane in TABLES[table][1]]


def fields(data, bits, count, bias, name):
    """`count` numbers of `bits` bits, stored little-endian with `bias` added. What follows must be zero."""
    end = bits * count
    if len(data) * 8 < end or int.from_bytes(data[end // 8:], "little") >> end % 8:
        raise BadInput(f"{name}: expected {count} fields of {bits} bits, then zeros")
    mask = (1 << bits) - 1
    return [(int.from_bytes(data[bits * i // 8:(bits * (i + 1) + 7) // 8], "little") >> bits * i % 8 & mask) - bias
            for i in range(count)]


def read_features(parts):
    """The 26 features of each site."""
    if len(parts) != len(FEATURE_PARTS):
        raise BadInput(f"features: expected {len(FEATURE_PARTS)} parts")
    flat = []
    for part, count in zip(parts, FEATURE_PARTS):
        flat += fields(part, 44, count, BIAS, "features")
    if max(flat) >= BIAS:  # so an entry of a free-gap row is below 2^373 on both sides
        raise BadInput("features: a number is not below 2^42")
    return [flat[FEATURES * i:FEATURES * (i + 1)] for i in range(SITES)]


def read_walks(data):
    """The walk of each site: eleven pairs of a site and a weight over 2^30.

    A record has 72 bytes: its number in 8 bytes, then the pairs, 15 and 30 bits each.
    """
    if len(data) != 72 * WALKS:
        raise BadInput(f"u8-walks: expected {WALKS} records of 72 bytes")
    walks = []
    for i in range(SITES):
        pairs = int.from_bytes(data[72 * i + 8:72 * i + 72], "little")
        walk = [(pairs >> 45 * t & 0x7FFF, pairs >> 45 * t + 15 & ONE - 1) for t in range(STEPS)]
        if int.from_bytes(data[72 * i:72 * i + 8], "little") != i or pairs >> 45 * STEPS \
                or max(site for site, _ in walk) >= SITES:
            raise BadInput(f"u8-walks: record {i} has the wrong form")
        walks.append(walk)
    return walks


def join(numbers, lane):
    """The column with these numbers in its lanes. Each must fit into its lane."""
    try:
        data = b"".join([x.to_bytes(lane // 8, "little") for x in numbers])
    except OverflowError as error:
        raise BadInput("a computed number leaves its field") from error
    return data.ljust(size(lane), b"\0")


def gap_rows(phi, walks):
    """The free-gap row of each site, 2^374 added to each entry, as 26 fields of 480 bits.

    The row of a site is 2^330 times its features, less FACTOR times the mean of the features along its
    walk. The mean is taken over 2^300. Step t closes with weight 2^30-q and goes on with weight q, and
    the last step always closes. A row is one long number, so one product acts on all 26 features.
    """
    packed = [sum(x << WIDE * j for j, x in enumerate(row)) for row in phi]
    bias = sum(GAP_BIAS << WIDE * j for j in range(FEATURES))
    for i, walk in enumerate(walks):
        mean, open_mass = 0, 1
        for t, (site, q) in enumerate(walk[:-1]):
            mean += open_mass * (ONE - q) * ONE ** (STEPS - 2 - t) * packed[site]
            open_mass *= q
        mean += open_mass * packed[walk[-1][0]]
        yield (ONE ** STEPS * packed[i] - FACTOR * mean + bias).to_bytes(WIDE // 8 * FEATURES, "little")


def parts(table, tables, band):
    """Yield (number, bytes) for each part of the table whose number is in the range `band`.

    `tables` maps the names in `inputs(table)` to lists of parts.
    """
    lanes = TABLES[table][1]
    if table == "ones":
        for number in band:
            yield number, join([1] * SITES, lanes[number])
        return
    phi = read_features(tables["features"])
    if table in ("wide", "thin"):
        for number in band:
            yield number, join([row[number] + BIAS for row in phi], lanes[number])
    elif table == "label":
        flat = fields(b"".join(tables["label-rows"]), 64, LABELS * FEATURES, 1 << 63, "label-rows")
        for number in band:
            row = flat[FEATURES * number:FEATURES * (number + 1)]
            yield number, join([sum(map(mul, row, site)) for site in phi], lanes[number])
    else:
        try:
            rows = list(gap_rows(phi, read_walks(b"".join(tables["u8-walks"]))))
        except OverflowError as error:
            raise BadInput("a computed number leaves its field") from error
        step = WIDE // 8
        for number in band:
            yield number, b"".join([row[step * number:step * (number + 1)] for row in rows])
