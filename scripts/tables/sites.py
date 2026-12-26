"""The files with the slacks and floors of the 60,000 labels at the 80 sites of the lower bound.

Each label has five slacks in two modes, exact and masked, one for each depth. It also has five floors. A
floor is at most every slack of the label at that depth, and at most the floor of every label whose tail is
this label. The slacks in turn follow from the floors by the rule in `Site.sweep`. The table wanted is the
greatest one, with all floors at most one.

Every step of the rule is monotone: smaller floors never give a larger slack. So one may start with all floors
at one and lower them wherever a slack is smaller, in any order. When nothing is left to lower, the table is
the greatest one, whatever the order was. The order here only saves time.

All arithmetic is exact on integers over 10^16, and every division is a floor.

The files have all sites side by side. So `site` computes the numbers of one site, and `parts` joins those of
all sites. The labels, kept sums and bills come from `lower.py`. This file knows no path and compares no hash.
"""

import struct
from array import array

UNIT = 10 ** 16
LEAST_RATE = 13962428658110000
LETTERS = "0123456789abcdefghijklmnopqrstuvwxyz"
SITES, LABELS, KEPT = 80, 60000, 14743
RECORD = 8 + 24 * SITES        # a number of 64 bits, then a lane of three words for each site


class BadInput(Exception):
    """An input has the wrong form, or a computed number leaves its field."""


def climb(owns, keeps, caps, starts):
    """Carry a value along a label: one step for each position."""
    value = 0
    for own, keep, cap, start in zip(owns, keeps, caps, starts):
        value = own + value * UNIT // cap + keep * start // UNIT
    return value


class Menu:
    """What all sites share: how the labels depend on each other, their rates and the caps of each position.

    `labels` in their order, `rates` the ten rates of each label, `caps` the five caps of the empty label. Of each
    label with at least two positions:

    parent  the label without its last position but one
    drop    its tail
    gap     the label that the last position but one closes, or 0
    source  for each mode the label whose row gives the stored start of its last position, or 0
    depth   and the entry of that row
    masked  whether the masked mode reads the floors of the source and not its exact slacks
    """

    def __init__(self, labels, rates, caps):
        place = {label: i for i, label in enumerate(labels)}
        count = len(labels)
        self.count, self.size = count, [len(label) for label in labels]
        self.rates = [[row[mode::2] for row in rates] for mode in (0, 1)]
        self.drop = [0] + [place["".join(map(min, label[1:], LETTERS[1:]))] for label in labels[1:]]
        self.kept = sorted(set(self.drop))
        upper = [list(map(max, row[::2], row[1::2])) for row in rates]
        for i in range(count - 1, 0, -1):
            upper[self.drop[i]] = list(map(max, upper[self.drop[i]], upper[i]))
        self.parent, self.gap, self.masked = [0] * count, [0] * count, [False] * count
        self.source, self.depth = [[0] * count, [0] * count], [[0] * count, [0] * count]
        self.caps = [[()] * count, [()] * count]
        state = [[None] * count, [None] * count]
        for mode in (0, 1):
            state[mode][1] = 0, False, 1 - mode
            self.caps[mode][1] = (caps[1 - mode],)
        for i in range(2, count):
            label = labels[i]
            at = len(label) - 1
            above = self.parent[i] = place[label[:at - 1] + LETTERS[at]]
            back = int(label[at - 1], 36)
            gap = self.gap[i] = place["".join(map(min, label[at - back:at], LETTERS[1:]))]
            for mode in (0, 1):
                seen, masked, depth = state[mode][above]
                seen, masked, depth = (gap, mode == 1 and back == at, 0) if gap else (seen, masked, depth + 1)
                state[mode][i] = seen, masked, depth
                if depth > 4:
                    cap = LEAST_RATE
                elif not seen:
                    cap = caps[depth]
                else:
                    cap = upper[seen][depth] if masked else rates[seen][2 * depth]
                self.caps[mode][i] = self.caps[mode][above] + (cap,)
                self.depth[mode][i] = min(depth, 4)
                if seen and depth < 5:
                    self.source[mode][i] = seen
                    if mode:
                        self.masked[i] = masked


class Site:
    """The table of one site while it is lowered.

    `keep` has the kept sum of each label, and `lower` its lower bill, zero where there is none.
    """

    def __init__(self, menu, keep, lower):
        self.menu, count = menu, menu.count
        self.a, self.b = UNIT + keep[0] + lower[0], UNIT + keep[0]
        self.owns, self.keeps = [()] * count, [()] * count
        self.owns[1], self.keeps[1] = (keep[1] + lower[1] + self.a,), (keep[1] + self.b,)
        for i in range(2, count):
            self.owns[i] = (keep[i] + lower[i],) + self.owns[menu.drop[i]]
            self.keeps[i] = (keep[i],) + self.keeps[menu.drop[i]]
        self.floors, self.setter = [[UNIT] * 5 for _ in range(count)], [[0] * 5 for _ in range(count)]
        self.exact, self.masked = [[0] * 5 for _ in range(count)], [0] * count
        self.rows = [[self.exact[j] for j in menu.source[0]],
                     [(self.floors if masked else self.exact)[j] for j, masked in zip(menu.source[1], menu.masked)]]
        # Of each mode and label: starts of its positions, when they last changed, what they were computed from
        self.starts = [[()] * count, [()] * count]
        self.changed, self.used = [[0] * count, [0] * count], [[-1] * count, [-1] * count]
        self.base, self.stored = [[0] * count, [0] * count], [[-1] * count, [-1] * count]
        self.time, self.moved = 0, []

    def chain(self):
        """The starts at depths 0 to 4 where no label has been seen. They follow from the floors of the empty label."""
        floor = self.floors[0]
        z4 = min(UNIT, (self.a - LEAST_RATE) * UNIT // (LEAST_RATE - self.b), floor[4])
        z3 = min(z4, floor[3])
        z2 = min(z3, floor[2])
        z1 = min(z2, floor[1])
        return [z1, z1, z2, z3, z4]

    def sweep(self, order):
        """Compute the slacks of these labels again where something changed, and lower the floors.

        `order` rises, starts with 1 and has the parent and the sources of each of its labels. Returns the number
        of slack rows that were computed. `moved` then has the labels that lowered a floor.

        The last position of a label starts with the larger of two numbers: the stored start, and the one that
        the positions before it can pay for. A label shares all other positions with its parent. The first slack
        is what the whole label can pay for, and each deeper slack is what the one before it can pay for.
        """
        menu, a, b = self.menu, self.a * UNIT, self.b
        size, parent, gap = menu.size, menu.parent, menu.gap
        owns, keeps, floors, exact, masked = self.owns, self.keeps, self.floors, self.exact, self.masked
        chain = self.chain()
        least = [0] + chain[1:]
        self.time += 1
        self.moved = []
        now, computed = self.time, 0
        for mode in (0, 1):
            starts, changed, used = self.starts[mode], self.changed[mode], self.used[mode]
            base, stored, rows = self.base[mode], self.stored[mode], self.rows[mode]
            depth, caps, rates = menu.depth[mode], menu.caps[mode], menu.rates[mode]
            for i in order:
                above = parent[i]
                if i == 1:
                    start = min(chain[1], floors[0][0]) if mode else chain[1]
                    if stored[1] == start:
                        continue
                    stored[1] = start
                    own_starts = (start,)
                else:
                    at = depth[i]
                    start = rows[i][at]
                    if start < least[at]:
                        start = least[at]
                    if used[i] == changed[above]:
                        if stored[i] == start:
                            continue
                        stored[i] = start
                        if base[i] > start:
                            start = base[i]
                        if starts[i][-1] == start:
                            continue
                    else:
                        used[i], stored[i] = changed[above], start
                        before, j = starts[above], gap[i]
                        if j:
                            n = size[j]
                            paid = climb(owns[j], keeps[j], caps[above][-n:], before[-n:]) * UNIT
                        else:
                            paid = a + b * before[-1]
                        base[i] = paid = paid // caps[i][-1] - UNIT
                        if paid > start:
                            start = paid
                    own_starts = starts[above] + (start,)
                starts[i], changed[i] = own_starts, now
                computed += 1
                r0, r1, r2, r3, r4 = rates[i]
                s0 = climb(owns[i], keeps[i], caps[i], own_starts) * UNIT // r0 - UNIT
                s1 = (a + b * s0) // r1 - UNIT
                s2 = (a + b * s1) // r2 - UNIT
                s3 = (a + b * s2) // r3 - UNIT
                s4 = (a + b * s3) // r4 - UNIT
                if mode:
                    masked[i] = s0
                else:
                    exact[i][:] = s0, s1, s2, s3, s4
                f0, f1, f2, f3, f4 = floors[i]
                if s0 < f0 or s1 < f1 or s2 < f2 or s3 < f3 or s4 < f4:
                    self.lower(i, (s0, s1, s2, s3, s4))
        return computed

    def lower(self, i, slacks):
        """Lower the floors of label i to its slacks, and then those of its tail, of the tail of that, and so on."""
        self.moved.append(i)
        j = i
        while True:
            floor, setter, below = self.floors[j], self.setter[j], False
            for d, slack in enumerate(slacks):
                if slack < floor[d]:
                    floor[d], setter[d], below = slack, i, True
            if not below or not j:
                return
            j = self.menu.drop[j]

    def few(self):
        """The labels that set the floors of the empty label, with everything that their slacks are computed from.

        If the last sweep lowered floors of a few labels only, these are among them too.
        """
        menu, found = self.menu, {0, 1}
        todo = self.setter[0] + (self.moved if len(self.moved) <= 64 else [])
        while todo:
            i = todo.pop()
            if i in found:
                continue
            found.add(i)
            todo += [menu.parent[i], menu.source[0][i], menu.source[1][i]]
            if menu.masked[i]:
                todo.append(self.setter[menu.source[1][i]][menu.depth[1][i]])
        return sorted(found - {0})

    def solve(self):
        """Lower everything until a sweep over all labels lowers nothing.

        The floors of the empty label act on every label, and the labels that set them settle slowly. So after
        each full sweep these few labels are swept alone until they have settled.
        """
        few, every = [1], range(1, self.menu.count)
        while True:
            self.sweep(few)
            while self.moved:
                self.sweep(few)
            self.sweep(every)
            if not self.moved:
                return
            few = self.few()


def prepare(lower, tables):
    """What all sites need, computed from the stored tables with the functions of `lower.py`."""
    try:
        labels = lower.all_labels(tables)
        rates = [list(map(int, row[1:])) for row in lower.rows_of(tables, "lower-rates", labels)]
        first = lower.lines(tables, "lower-certificate", 2 + lower.SOURCES + LABELS)[1][:5]
        menu = Menu(labels, rates, [max(int(x) * 10 ** 9, LEAST_RATE) for x in first])
        if len(menu.kept) != KEPT:
            raise BadInput("lower-order: wrong number of tails")
        place, paid = {label: i for i, label in enumerate(labels)}, lower.paid_rows(tables, labels)
        bills = array("Q")
        for _, low, _ in lower.bills(tables, range(len(paid))):
            bills.extend(low)
        return menu, lower.kept_sums(tables), [place[row[0]] for row in paid], bills
    except (ValueError, TypeError, LookupError, ArithmeticError, struct.error, lower.BadInput) as error:
        raise BadInput(f"lanes: {type(error).__name__}: {error}") from error


def site(shared, number):
    """The numbers of one site: exact slacks, masked slacks and own sums of all labels, kept floors, chain."""
    menu, keep, seats, bills = shared
    lower = [0] * menu.count
    for i, bill in zip(seats, bills[number::SITES]):
        lower[i] = bill
    try:
        table = Site(menu, keep, lower)
        table.solve()
        top = table.floors[0][0]
        return (array("Q", [top] + [row[0] for row in table.exact[1:]]), array("Q", [top] + table.masked[1:]),
                array("Q", keep[:1] + [x + y for x, y in zip(keep[1:], lower[1:])]),
                array("Q", [x for i in menu.kept for x in table.floors[i]]), array("Q", table.chain() + [table.a]))
    except (ValueError, LookupError, ArithmeticError) as error:
        raise BadInput(f"site {number}: {type(error).__name__}: {error}") from error


def inputs(table):
    """The stored tables that this table is computed from."""
    return TABLES[table][0]


def sizes(table):
    """The sizes of all parts."""
    return TABLES[table][1]


def parts(table, results, band):
    """Yield (number, bytes) for each part of the table whose number is in the range `band`.

    `results` has the numbers of all sites in order. A record is its number and a lane of three words for each site.
    Part k has the records 512k to 512k+511.

    lanes-sites  record i: the exact slack, the masked slack and the own sum of label i
    lanes-kept   record 2k: the floors 0, 1 and 2 of kept row k, record 2k+1: the floors 3 and 4 and a zero
    lanes-chain  records 0 to 4: the chain at this depth and two zeros, record 5: 10^16 plus the own sum of
                 the empty label and its bill, and two zeros
    """
    columns = []
    for exact, masked, own, kept, chain in results:
        if table == "lanes-sites":
            columns += [exact, masked, own]
        elif table == "lanes-kept":
            for d in range(3):
                column = array("Q", bytes(16 * KEPT))
                column[::2] = kept[d::5]
                if d < 2:
                    column[1::2] = kept[3 + d::5]
                columns.append(column)
        else:
            columns += [chain, array("Q", bytes(48)), array("Q", bytes(48))]
    for number in band:
        first, last = 512 * number, min(512 * number + 512, len(columns[0]))
        block, step = array("Q", bytes(RECORD * (last - first))), RECORD // 8
        block[::step] = array("Q", range(first, last))
        for at, column in enumerate(columns, 1):
            block[at::step] = column[first:last]
        yield number, block.tobytes()


def cut_sizes(count):
    """The sizes of files with 512 records, the last one fewer."""
    return [RECORD * min(512, count - at) for at in range(0, count, 512)]


INPUTS = tuple(f"lower-{x}" for x in ("order", "rates", "copies", "left", "right", "keep", "certificate", "settings"))
TABLES = {"lanes-chain": (INPUTS, cut_sizes(6)), "lanes-kept": (INPUTS, cut_sizes(2 * KEPT)),
          "lanes-sites": (INPUTS, cut_sizes(LABELS))}
