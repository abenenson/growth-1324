"""The chart of the lower bound: a table with 3,321 rows and 2,498 columns, and the addresses of its labels.

Only the labels of the 2,400 sources are read. They decide the rows, the columns and their order.

A row or a column is a label a_1 ... a_m with a_k <= k. Clipping lowers each letter to its position. The block at
position k of a label is the clipped piece of a_k letters that ends there.

rows     the sources, closed under two steps: take a beginning, or take a clipped ending inside the last block.
         They are sorted by length and then by letters
columns  the sources, closed under two steps: take a clipped ending, or take a block

Each cell has a total T and a step S, both with a lower and an upper end. In row a and column b, with a' the row a
without its last letter, T(a, b) = T(a', b) + S(a, b), and

    S(a, b) = [ sum over v and k of S(a_1..a_k, ending of b after v) * T(ending of a after k, block of b at v)
                without the terms that contain the cell itself, + r * T(a', b) if a_m = m ] / (g - r or g - 2r)

Here g is 11.000001 and r the fixed point of r = 1 + r*r/g, and the divisor has 2r if a_m = m. An ending of a is
cut to the last block of a. In the row of the empty label, T and S are both the total of row b and column 0. Units
are 10^-24. The lower end is computed with lower ends and rounded down, the upper end with upper ends and rounded up.

This file knows no path and compares no hash.
"""

import struct
from array import array
from functools import lru_cache, partial
from itertools import pairwise
from math import sumprod
from operator import itemgetter, sub

UNIT = 10 ** 24
GROWTH = 11000001 * 10 ** 18
SOURCES, ROWS, COLUMNS = 2400, 3321, 2498
LONGEST = 18                   # letters of a label, so 19 addresses of each kind
WIDE, WORDS = 64, 40           # cells in a record, records in a row
ROWS_IN_PART = 16


class BadInput(Exception):
    """An input has the wrong form, or a computed number leaves its field."""


def clip(label):
    return tuple(map(min, label, range(1, len(label) + 1)))


def beginnings(a):
    return [a[:k] for k in range(len(a) + 1)]


def last_endings(a):
    """For k from 0 to m the ending with k letters, or the last block if that is shorter."""
    return [clip(a[len(a) - min(k, a[-1]):]) for k in range(len(a) + 1)] if a else [a]


def endings(b):
    return [clip(b[v:]) for v in range(len(b) + 1)]


def blocks(b):
    return [()] + [clip(b[v - b[v - 1]:v]) for v in range(1, len(b) + 1)]


def closure(labels, *steps):
    found, todo = set(labels), list(labels)
    while todo:
        label = todo.pop()
        for new in {x for step in steps for x in step(label)} - found:
            found.add(new)
            todo.append(new)
    return found


def tree_order(labels):
    """The order of the columns. The last letter of a column is its length.

    Without this letter it is some front and then the last block. The block is a column too, the parent. The order
    goes through this tree depth first, and the children of a parent are sorted by the length and letters of the front.
    """
    children = {b: [] for b in labels}
    for b in labels:
        if b:
            cut = len(b) - 1 - (b[-2] if len(b) > 1 else 0)
            if b[-1] != len(b) or b[cut:-1] not in children:
                raise BadInput("lower-certificate: a column does not end with its length")
            children[b[cut:-1]].append((cut, b[:cut], b))
    order, todo = [], [()]
    while todo:
        b = todo.pop()
        order.append(b)
        todo += [child[2] for child in sorted(children[b], reverse=True)]
    return order


def source_labels(certificate):
    """The labels in lines 3 to 2,402 of the certificate."""
    lines = certificate.decode("ascii").split("\n")[2:2 + SOURCES]
    words = [line.split(" ")[0] for line in lines]
    labels = [() if word == "-" else tuple(int(letter, 36) for letter in word) for word in words]
    if len(set(labels)) != SOURCES or any(len(x) > LONGEST or x != clip(x) for x in labels):
        raise BadInput("lower-certificate: the labels of the sources are not the expected ones")
    return labels


def root():
    """The lower and the upper end of r."""
    r, before = UNIT, 0
    while r != before:
        r, before = UNIT + r * r // GROWTH, r
    return r, r + 3


def picker(places):
    """A function that takes these places of a list, always as a tuple."""
    return itemgetter(*places) if len(places) > 1 else lambda items: (items[places[0]],)


class Chart:
    def __init__(self, certificate):
        self.sources = labels = source_labels(certificate)
        self.rows = sorted(closure(labels, beginnings, last_endings), key=lambda a: (len(a), a))
        self.columns = tree_order(closure(labels, endings, blocks))
        if (len(self.rows), len(self.columns)) != (ROWS, COLUMNS):
            raise BadInput("lower-certificate: the chart has another size")
        row, column = ({x: i for i, x in enumerate(xs)} for xs in (self.rows, self.columns))
        self.first = [[row[x] for x in beginnings(a)] for a in self.rows]
        self.last = [[row[x] for x in last_endings(a)] for a in self.rows]
        self.after = [[column[x] for x in endings(b)] for b in self.columns]
        self.block = [[column[x] for x in blocks(b)] for b in self.columns]
        self.axis = [row[b] for b in self.columns]
        self.root = root()
        self.pick = [(picker(x), picker(y)) for x, y in zip(self.after, self.block)]
        self.order = sorted(range(COLUMNS), key=lambda j: len(self.columns[j]))
        self.zero = [self.column_zero(end) for end in (0, 1)]
        self.cells = {0: self.pack(*([self.zero[end][i] for i in self.axis] for end in (0, 1)))}
        self.total = lru_cache(maxsize=512)(partial(unpack, self.cells))

    def column_zero(self, end):
        """The totals of column 0. They depend on nothing else."""
        found = [[self.root[end]]]
        for i in range(1, ROWS):
            found.append(self.solve(i, end, found.__getitem__, [0]))
        return [x for x, in found]

    def solve(self, i, end, total, order):
        """One end of the totals of row i. `total` gives those of an earlier row, `order` the columns, shorter first.

        Let w be the last letter. The endings with w or more letters are all the last block. So the terms with these
        endings have a common factor, and their steps add up to one total. There remain w + 1 products for each v.

        The row starts with the totals of the row without the last letter, and with steps zero. This leaves out the
        terms that contain the cell itself, and for a_m = m it puts r * T(a', b) in the place of r * T(a, b).
        """
        size, w = len(self.rows[i]), self.rows[i][-1]
        first, last = self.first[i], self.last[i]
        before = total(first[size - 1])
        chain = [total(first[k]) for k in range(size - w, size)] + [before]
        steps = zip(chain[0], *(map(sub, y, x) for x, y in pairwise(chain)))
        ends = zip(before if w == size else total(last[w]), *(total(last[k]) for k in range(w - 1, -1, -1)))
        steps, ends, found = list(steps), list(ends), list(before)
        divisor = GROWTH - (2 if w == size else 1) * self.root[end]
        for j in order:
            after, block = self.pick[j]
            paid = sum(map(sumprod, after(steps), block(ends)))
            step = -(-paid // divisor) if end else paid // divisor
            found[j] += step
            steps[j] = steps[j][:-1] + (step if w else found[j],)
            if w == size:
                ends[j] = (found[j],) + ends[j][1:]
        return found

    def pack(self, low, high):
        """A row as it stands in the file: for each cell the lower end in 128 bits and the width in 64."""
        row = array("Q", bytes(24 * WIDE * WORDS))
        row[:3 * COLUMNS:3] = array("Q", [x & 0xFFFFFFFFFFFFFFFF for x in low])
        row[1:3 * COLUMNS:3] = array("Q", [x >> 64 for x in low])
        row[2:3 * COLUMNS:3] = array("Q", map(sub, high, low))
        return row

    def fill(self, i):
        """Compute row i. All rows that it reads are there already, for example all rows before it."""
        self.cells[i] = self.pack(*(self.solve(i, end, lambda k: self.total(k, end), self.order) for end in (0, 1)))

    def fill_before(self, stop):
        """Compute all rows before this one that are not there. The rows are filled in their order."""
        for i in range(len(self.cells), stop):
            self.fill(i)

    def part(self, number):
        """The records of 16 rows. Each has its number and then 64 cells. The last cells of a row are zero."""
        out = array("Q")
        for i in range(ROWS_IN_PART * number, min(ROWS_IN_PART * (number + 1), ROWS)):
            for k in range(WORDS):
                out.append(WORDS * i + k)
                out += self.cells[i][3 * WIDE * k:3 * WIDE * (k + 1)]
        return out.tobytes()


def unpack(cells, i, end):
    """One end of the totals of a row."""
    row = cells[i][:3 * COLUMNS]
    low = [x + (y << 64) for x, y in zip(row[::3], row[1::3])]
    return [x + y for x, y in zip(low, row[2::3])] if end else low


@lru_cache(maxsize=1)
def chart_of(certificate):
    """The chart of this certificate. The last one is kept with its rows, because the prices read them too."""
    return Chart(certificate)


def index(labels):
    """A record of 24 bytes for each label: its letters, each raised by one, as a number in base 32, and its place in
    the list. They are sorted by the first."""
    words = sorted((sum(x + 1 << 5 * k for k, x in enumerate(reversed(a))), i) for i, a in enumerate(labels))
    return b"".join(word.to_bytes(16, "little") + i.to_bytes(8, "little") for word, i in words)


def addresses(number, label, one, two, axis):
    """A record of 80 bytes. Its number, and in 9 words from the lowest bit: the length in 5 bits, 18 letters of 5
    bits, two lists of 19 addresses of 12 bits, and the row with the label of a column in 12 bits."""
    word, at = len(label), 5
    for places, width, count in ((label, 5, LONGEST), (one, 12, LONGEST + 1), (two, 12, LONGEST + 1), ([axis], 12, 1)):
        for k, x in enumerate(places):
            word |= x << at + width * k
        at += width * count
    return number.to_bytes(8, "little") + word.to_bytes(72, "little")


def inputs(table):
    """The stored tables that this table is computed from."""
    return ("lower-certificate",)


def sizes(table):
    """The sizes of all parts."""
    return TABLES[table]


def parts(table, tables, band):
    """Yield (number, bytes) for each part of the table whose number is in the range `band`.

    chart-rows        the addresses of each row: its beginnings and its last endings
    chart-cols        the addresses of each column: its endings, its blocks, and the row with this label
    chart-row-index   the number of each row, found by its label
    chart-col-index   the number of each column, found by its label
    chart-zero        for each row its number and the cell in column 0
    chart-cells       all cells, 16 rows in a part. A part needs all rows before it
    chart-cells-last  the number of the last record in each part of chart-cells
    """
    try:
        if table == "chart-cells-last":
            found = [size // (8 + 24 * WIDE) for size in TABLES["chart-cells"]]
            yield 0, struct.pack(f"<{len(found)}Q", *(sum(found[:k + 1]) - 1 for k in range(len(found))))
            return
        chart = chart_of(b"".join(tables["lower-certificate"]))
        if table == "chart-rows":
            yield 0, b"".join(map(addresses, range(ROWS), chart.rows, chart.first, chart.last, [0] * ROWS))
        elif table == "chart-cols":
            yield 0, b"".join(map(addresses, range(COLUMNS), chart.columns, chart.after, chart.block, chart.axis))
        elif table in ("chart-row-index", "chart-col-index"):
            yield 0, index(chart.rows if table == "chart-row-index" else chart.columns)
        elif table == "chart-zero":
            yield 0, b"".join(struct.pack("<4Q", i, x & 0xFFFFFFFFFFFFFFFF, x >> 64, y - x)
                              for i, (x, y) in enumerate(zip(*chart.zero)))
        else:
            for number in band:
                chart.fill_before(min(ROWS_IN_PART * (number + 1), ROWS))
                yield number, chart.part(number)
    except (ValueError, LookupError, ArithmeticError, struct.error) as error:
        raise BadInput(f"{table}: {type(error).__name__}: {error}") from error


TABLES = {
    "chart-rows": [80 * ROWS], "chart-cols": [80 * COLUMNS], "chart-row-index": [24 * ROWS],
    "chart-col-index": [24 * COLUMNS], "chart-zero": [32 * ROWS], "chart-cells-last": [1664],
    "chart-cells": [(8 + 24 * WIDE) * WORDS * min(ROWS_IN_PART, ROWS - i) for i in range(0, ROWS, ROWS_IN_PART)]}
