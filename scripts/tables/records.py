"""The records of the upper bound, computed from its graph, its labels and its coefficients.

The graph has 392,348 rows. A row reads eight records of 26 numbers and has up to eight outputs, which are
records of the same form. Row by row this gives

Outputs        the record of each output that is used
Gauges         a number for each row that bounds the size of what the row reads
Copies         for some outputs of fine rows a gauge and a second record, which the coarse rows read
OutputStarts   the number of outputs before each row, and at the end the number of all outputs
CopyStarts     the same for the copies
LabelFlags     a zero for the number one and for each label: no coarse row reads them

A fine row uses the fields 0 to 19 and 20 to 25 of a record. A coarse row uses 0 to 9 and 20 to 25, and the
fields between them are zero. Every number is an integer over 2^40.

Everything comes from one pass, so it is one table. A product of a row with a table of coefficients is
computed for all fields at once: the coefficients of one input stand in one long integer, 128 bits for each
field. All arithmetic is exact. Each rounding is written out below.

This file knows no path and compares no hash. `scripts/generate` does both.
"""

import struct
from itertools import accumulate
from math import isqrt, sumprod

ROWS, LABELS, OUTPUTS, COPIES = 392348, 6918, 1043642, 74685
EDGE, RECORD, COPY = 44, 208, 216              # bytes
FIELDS, TAIL = 20, 160                         # fields before the last six, and where these six start
ONE = 1 << 40
LANE, HALF = 128, 1 << 127

# Where the coefficients stand among the 43,196 numbers of `maps`
COEFFICIENTS = 43196
FINE = dict(fields=20, rank=14, table=0, shift=32000, gauge=35256)
COARSE = dict(fields=10, rank=12, table=25600, shift=32056, gauge=40056)
ENDS, COPY_SHIFT, COPY_GAUGE = 32119, 32112, 42136

# Bytes of a record, number of records, records in a file. A last record of zeros fills the 32-bit kinds up to 64 bits.
KINDS = {
    "Copies": (COPY, COPIES, 4800),
    "CopyStarts": (4, ROWS + 2, 1 << 18),
    "Gauges": (8, ROWS, 1 << 17),
    "LabelFlags": (4, LABELS + 2, 1 << 18),
    "OutputStarts": (4, ROWS + 2, 1 << 18),
    "Outputs": (RECORD, OUTPUTS, 4992),
}
TABLES = {"decode-records": [size * min(step, count - at) for size, count, step in KINDS.values()
                             for at in range(0, count, step)]}


class BadInput(Exception):
    """An input has the wrong form, or a computed number leaves its field."""


def pack(numbers):
    """Signed numbers side by side in one integer, the first one lowest."""
    return sum(x << LANE * i for i, x in enumerate(numbers))


def units(total, rounding, lanes):
    """Every lane plus its `rounding`, divided by 2^40 and rounded down.

    `rounding` also has 2^127 in every lane, so no lane is negative. After the division this bit is in the upper
    half of the lane. The lower half is the signed result.
    """
    return memoryview((total + rounding >> 40).to_bytes(LANE // 8 * lanes, "little")).cast("q")[::2]


class Gauge:
    """The gauge of the numbers x_0, x_1, ...: the root of a sum of squares, rounded up.

    There is a square for |H_i x| for each row H_i of a matrix, and for |s_c (x_c - x_(c - step))| for each c. Without
    a predecessor it is |s_c x_c|. Each of them is divided by 2^40 and rounded up before it is squared.
    """

    def __init__(self, maps, at, rank, width, step):
        self.rank, self.first = rank, (0,) * step
        self.columns = [pack(maps[at + c:at + rank * width:width]) for c in range(width)]
        self.steps = maps[at + rank * width:at + (rank + 1) * width]
        self.down, self.up = pack([HALF] * rank), pack([HALF + ONE - 1] * rank)

    def value(self, x):
        total = sumprod(x, self.columns)
        down, up = units(total, self.down, self.rank), units(total, self.up, self.rank)
        terms = [max(b, -a) for a, b in zip(down, up)]  # the absolute value, rounded up
        terms += [abs(s * (b - a)) + ONE - 1 >> 40 for s, a, b in zip(self.steps, self.first + x, x)]
        squares = sumprod(terms, terms)
        return isqrt(squares - 1) + 1 if squares else 0


class Tier:
    """The coefficients of the fine or of the coarse rows."""

    def __init__(self, maps, fields, rank, table, shift, gauge):
        width = 8 * fields
        self.fields, self.gap = fields, bytes(8 * (FIELDS - fields))
        self.numbers = struct.Struct(f"<{width}q")
        self.gauge = Gauge(maps, gauge, rank, width, fields)
        self.columns = []                      # for each slot a column for each input
        for slot in range(8):
            begin = table + slot * fields * width
            rows = [maps[at:at + width] for at in range(begin, begin + fields * width, width)]
            others = [shift + 7 * slot, *(ENDS + 56 * i + 7 * slot for i in range(48))]
            self.columns.append([pack(column) for column in zip(*rows)]
                                + [pack([maps[at], *(0,) * (fields - 1), *maps[at + 1:at + 7]]) for at in others])
        # Field 0 is rounded up, and 2 is added. The last six are rounded up. The others are rounded to the nearest.
        self.rounding = pack([HALF + 3 * ONE - 1, *[HALF + ONE // 2] * (fields - 1), *[HALF + ONE - 1] * 6])

    def row(self, use, sources):
        """The gauge of a row that reads the eight records `sources`, and the slot and record of each used output.

        The inputs of an output are the first fields of the eight records, the gauge, and the last six fields of the
        eight records. The gauge and the last six fields enter field 0 and the last six fields only.
        """
        end = 8 * self.fields
        x = self.numbers.unpack(b"".join([record[:end] for record in sources]))
        ends = struct.unpack("<48q", b"".join([record[TAIL:] for record in sources]))
        gauge = self.gauge.value(x)
        inputs, outputs = (*x, gauge, *ends), []
        for slot in range(8):
            if use >> slot & 1:
                data = units(sumprod(inputs, self.columns[slot]), self.rounding, self.fields + 6).tobytes()
                outputs.append((slot, data[:end] + self.gap + data[end:]))
        return gauge, outputs


class Copier:
    """Turns an output of a fine row into the copy that coarse rows read."""

    def __init__(self, maps):
        self.gauge = Gauge(maps, COPY_GAUGE, 10, 10, 10)
        self.shift = maps[COPY_SHIFT:COPY_SHIFT + 7]

    def copy(self, record):
        """The gauge of the fields 10 to 19, then the record without these fields.

        A multiple of the gauge, rounded up, is added to field 0 and to each of the last six.
        """
        v = struct.unpack("<26q", record)
        gauge = self.gauge.value(v[10:20])
        first, *last = [a + (gauge * s + ONE - 1 >> 40) for a, s in zip((v[0], *v[20:]), self.shift)]
        return struct.pack("<27q", gauge, first, *v[1:10], *(0,) * 10, *last)


def read(tables):
    """The rows of the graph, the label records and the coefficients."""
    edges, labels, maps = (b"".join(tables[name]) for name in inputs("decode-records"))
    for name, data, size in (("decode-edges", edges, EDGE * ROWS), ("decode-labels", labels, RECORD * LABELS),
                             ("maps", maps, 8 * COEFFICIENTS)):
        if len(data) != size:
            raise BadInput(f"{name}: expected {size} bytes")
    return (struct.iter_unpack("<11i", edges), [labels[at:at + RECORD] for at in range(0, len(labels), RECORD)],
            struct.unpack(f"<{COEFFICIENTS}q", maps))


def starts(counts):
    """The sum of the counts before each row, the sum of all counts, and a zero."""
    return [struct.pack("<I", x) for x in (*accumulate(counts, initial=0), 0)]


def records(tables):
    """The records of each kind.

    A row of the graph is: 1 for coarse or 0 for fine, a bit for each used output, a bit for each output that coarse
    rows read, and eight codes for what it reads. Code 0 is the record of the number one, code -n is label n, and
    code 8 r + s + 1 is the output s of an earlier row r. A coarse row that reads an output of a fine row gets its copy.
    """
    edges, labels, maps = read(tables)
    tiers, copier = (Tier(maps, **FINE), Tier(maps, **COARSE)), Copier(maps)
    # What a fine and what a coarse row finds under a code. Python counts the codes of the labels from the end.
    fine = [struct.pack("<26q", ONE, *(0,) * 25), *(None,) * (8 * ROWS), *reversed(labels)]
    coarse = [None] * len(fine)
    outputs, copies, gauges, output_counts, copy_counts = [], [], [], [], []
    for row, (tier, use, wanted, *codes) in enumerate(edges):
        if tier not in (0, 1) or not 0 < use < 256 or not all(-LABELS <= x <= 8 * row for x in codes):
            raise BadInput(f"decode-edges: row {row} has the wrong form")
        known = coarse if tier else fine
        sources = [known[x] for x in codes]
        if None in sources:
            raise BadInput(f"decode-edges: row {row} reads a record that is not there")
        gauge, found = tiers[tier].row(use, sources)
        copied = len(copies)
        for slot, record in found:
            code = 8 * row + slot + 1
            fine[code] = record
            if tier:
                coarse[code] = record
            elif wanted >> slot & 1:
                copies.append(copier.copy(record))
                coarse[code] = copies[-1][8:]
            outputs.append(record)
        gauges.append(struct.pack("<q", gauge))
        output_counts.append(len(found))
        copy_counts.append(len(copies) - copied)
    return {"Copies": copies, "CopyStarts": starts(copy_counts), "Gauges": gauges,
            "LabelFlags": [bytes(4)] * (LABELS + 2), "OutputStarts": starts(output_counts), "Outputs": outputs}


def inputs(table):
    """The stored tables that this table is computed from."""
    return "decode-edges", "decode-labels", "maps"


def sizes(table):
    """The sizes of all parts."""
    return TABLES[table]


def files(found):
    """The records of all kinds, cut into files in the order of `KINDS`."""
    for kind, (_, count, step) in KINDS.items():
        if len(found[kind]) != count:
            raise BadInput(f"decode-edges: expected {count} records of the kind {kind}, not {len(found[kind])}")
        for at in range(0, count, step):
            yield b"".join(found[kind][at:at + step])


def parts(table, tables, band):
    """Yield (number, bytes) for each part of the table whose number is in the range `band`."""
    try:
        for number, data in enumerate(files(records(tables))):
            if number in band:
                yield number, data
    except (ValueError, TypeError, LookupError, ArithmeticError, struct.error) as error:
        raise BadInput(f"{table}: {type(error).__name__}: {error}") from error
