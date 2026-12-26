"""The fold tables of the fine and the coarse tier, computed from the stored matrices.

A fold table has one record for each of the 16,796 sites. A record has eight blocks, one for each
reserve, and a block has 2m+1 signed numbers of 128 bits: m products carried from earlier positions,
the value of the reserve, and m products that leave the site.

The nodes form a tree. The state of a node depends only on the state of its parent and on the stored
features of its own site. The sites of a part are scattered over the tree, so a part is complete only near
the end of a walk. To save memory, a walk can compute a band of parts alone. It leaves out every subtree
without a site of the band. Bands are independent of each other.

A state is one long integer with 8(2m+1) lanes of 192 bits, and one operation acts on all lanes at once.
Every lane holds a number plus 2^161, so that no lane is negative and none reaches into the next one.
Weights and factors are integers over 2^30. All arithmetic is exact, and each rounding is written out.

This file knows no path and compares no hash. `scripts/generate` does both.
"""

import sys
from array import array
from operator import mul

TIERS = {"fine": (20, 174), "coarse": (10, 92)}  # features in a product, products in a block
SITES, NODES, FEATURES, RESERVES = 16796, 23714, 26, 8
PART = 1 << 20
ONE = 1 << 30
FACTOR = ONE - 424128020
UPWARD = (0, 20, 21, 22, 23, 24, 25)  # the features that the upward coefficients belong to
LANE, BIAS = 192, 1 << 161
FEATURE_PARTS = (190650, 190650, 55396)


class BadInput(Exception):
    """An input has the wrong form, or a computed number leaves its field."""


def inputs(tier):
    """The stored tables that this tier reads."""
    return ("features", "walk-nodes", f"close-{tier}", f"direct-{tier}", f"up-{tier}")


def shape(tier):
    """Bytes of one record, and the sizes of all parts of the table."""
    record = RESERVES * (2 * TIERS[tier][1] + 1) * 16
    total = record * SITES
    return record, [min(PART, total - at) for at in range(0, total, PART)]


def fields(data, size, count, bias, name):
    """`count` numbers of `size` bits, stored little-endian with `bias` added. What follows must be zero."""
    end = size * count
    if len(data) * 8 < end or int.from_bytes(data[end // 8:], "little") >> end % 8:
        raise BadInput(f"{name}: expected {count} fields of {size} bits, then zeros")
    mask = (1 << size) - 1
    return [(int.from_bytes(data[size * i // 8:(size * (i + 1) + 7) // 8], "little") >> size * i % 8 & mask) - bias
            for i in range(count)]


def bits(value, start, count):
    return value >> start & (1 << count) - 1


def ones(count, step):
    """The number with a one at each of `count` places, `step` bits apart."""
    return ((1 << step * count) - 1) // ((1 << step) - 1)


def read_walk(data):
    """The nodes, the children of each node, and all nodes with parents first. Refuses what is not one tree."""
    words = fields(data, 256, NODES, 0, "walk-nodes")
    kids, order, seen = [[] for _ in words], [0], {0}
    for i in order:  # `order` grows while it is read
        kid = bits(words[i], 24, 16)
        while kid:
            if kid >= NODES or kid in seen:
                raise BadInput(f"walk-nodes: node {kid} is out of range or has two parents")
            seen.add(kid)
            kids[i].append(kid)
            order.append(kid)
            kid = bits(words[kid], 40, 16)
    if len(seen) != NODES:
        raise BadInput(f"walk-nodes: {NODES - len(seen)} nodes are not reached")
    if sorted(bits(w, 0, 16) for w in words if is_site(w)) != list(range(SITES)):
        raise BadInput(f"walk-nodes: the sites are not 0 to {SITES - 1}, each once")
    return words, kids, order


def is_site(word):
    return bits(word, 16, 8) == 0


def fold_parts(tier, tables, band):
    """Yield (number, bytes) for each part of the fold table whose number is in the range `band`.

    `tables` maps the names in `inputs(tier)` to lists of parts.
    """
    if sys.byteorder != "little":
        raise BadInput("this script needs a little-endian machine")
    k, m = TIERS[tier]
    width = 2 * m + 1          # lanes in a block
    block = LANE * width       # bits in a block

    if len(tables["features"]) != len(FEATURE_PARTS):
        raise BadInput(f"features: expected {len(FEATURE_PARTS)} parts")
    flat = []
    for part, count in zip(tables["features"], FEATURE_PARTS):
        flat += fields(part, 44, count, 1 << 42, "features")
    phi = [flat[FEATURES * i:FEATURES * (i + 1)] for i in range(SITES)]
    del flat
    matrix = {x: fields(b"".join(tables[f"{x}-{tier}"]), 128, RESERVES * k * m, 1 << 127, f"{x}-{tier}")
              for x in ("close", "direct")}
    up = fields(b"".join(tables[f"up-{tier}"]), 64, RESERVES * len(UPWARD), 1 << 63, f"up-{tier}")
    words, kids, order = read_walk(b"".join(tables["walk-nodes"]))

    every = ones(RESERVES * width, LANE)
    starts = ones(RESERVES, block)
    low = ones(m, LANE) * starts                       # the first m lanes of every block
    middle = low << LANE * m                           # the next m lanes
    tops = starts << LANE * 2 * m                      # the last lane, which holds the reserve

    def column(x, j):
        """The coefficients of feature j in matrix x, each in its lane."""
        return sum(matrix[x][RESERVES * k * l + k * r + j] << LANE * (width * r + l)
                   for r in range(RESERVES) for l in range(m))

    close, direct = ([column(x, j) for j in range(k)] for x in ("close", "direct"))

    # Products are rounded to the nearest integer over 2^60. The lanes are made positive with 2^191.
    half, keep = low * ((1 << 191) + (1 << 59)), low * ((1 << 132) - 1)

    def dots(columns, row):
        return sum(map(mul, row, columns)) + half >> 60 & keep

    lift = low * (BIAS - (1 << 131)) + middle * BIAS

    def close_word(site):
        """The close products of a site and its eight upward reserves, which are rounded up."""
        row = phi[site]
        word = dots(close, row) + lift
        for r in range(RESERVES):
            value = sum(row[c] * up[len(UPWARD) * r + e] for e, c in enumerate(UPWARD))
            word += (-(-value >> 30) + BIAS) << LANE * (width * r + 2 * m)
        return word

    # A mean with weights q and 2^30-q. Products go to the nearest integer, reserves are rounded up.
    offset, mask = every * (ONE // 2) + tops * (ONE // 2 - 1), every * ((1 << 162) - 1)
    six, one = (1 << 6 * block) - 1, (1 << block) - 1
    empty = ones(width, LANE) * BIAS                   # a block of zeros

    def enter(above, word, q):
        """One step down. The parent's blocks move down by one, the site's blocks move up by one."""
        kept = (above >> block) + (above >> 7 * block << 7 * block)
        added = empty + ((word & six) << block) + (word >> 7 * block << 7 * block)
        return q * kept + (ONE - q) * added + offset >> 30 & mask

    # At the root every reserve is computed from the next higher one.
    word, q = close_word(bits(words[0], 88, 16)), bits(words[0], 136, 32)
    blocks = [word >> 7 * block & one]
    for r in range(6, -1, -1):
        below = word >> (r - 1) * block & one if r else empty
        blocks.insert(0, q * blocks[0] + (ONE - q) * below + (offset & one) >> 30 & mask & one)
    root = sum(b << block * r for r, b in enumerate(blocks))

    unbias = every * (BIAS - (1 << 127))
    slot, shift = low * ((FACTOR + 1) * (BIAS >> 30)), low << 127
    halves, low_lane, low_mean = low * (ONE // 2), low * ((1 << LANE) - 1), low * ((1 << 162) - 1)

    def lanes(value):
        """The two lower words of 64 bits of every lane. The third must be zero."""
        try:
            a = array("Q", value.to_bytes(RESERVES * width * 24, "little"))
        except OverflowError as error:
            raise BadInput("a computed number leaves its field") from error
        if any(a[2::3]):
            raise BadInput("a computed number leaves its field of 128 bits")
        return a[0::3], a[1::3]

    record, sizes = shape(tier)

    def site_record(state, site):
        carried = lanes(state - unbias)
        scaled = FACTOR * (state & low_lane) + halves >> 30 & low_mean
        leaving = lanes(scaled + dots(direct, phi[site][:k]) - slot + shift)
        out = array("Q", bytes(record))
        for r in range(RESERVES):
            to, at = 2 * width * r, width * r
            for h in (0, 1):
                out[to + h:to + h + 2 * m:2] = carried[h][at:at + m]
                out[to + h + 2 * m] = carried[h][at + 2 * m]
                out[to + h + 2 * m + 2:to + h + 2 * width:2] = leaving[h][at:at + m]
        return out.tobytes()

    def in_band(site):
        return record * site // PART < band.stop and (record * (site + 1) - 1) // PART >= band.start

    needed = [False] * NODES
    for i in reversed(order):
        own = is_site(words[i]) and in_band(bits(words[i], 0, 16))
        needed[i] = own or any(needed[kid] for kid in kids[i])

    unfinished = {number: bytearray(sizes[number]) for number in band}
    left = {number: sizes[number] for number in band}
    stack = [(0, None)]
    while stack:
        i, above = stack.pop()
        if above is None:
            state = root
        else:
            state = enter(above, close_word(bits(words[i], 88, 16)), bits(words[i], 136, 32))
        stack += [(kid, state) for kid in kids[i] if needed[kid]]
        if not is_site(words[i]):
            continue
        site = bits(words[i], 0, 16)
        data, at = memoryview(site_record(state, site)), record * site
        while data:
            number, start = divmod(at, PART)
            piece = data[:PART - start]
            if number in band:
                unfinished[number][start:start + len(piece)] = piece
                left[number] -= len(piece)
                if not left[number]:
                    yield number, unfinished.pop(number)
            data, at = data[len(piece):], at + len(piece)
    if unfinished:
        raise BadInput(f"{len(unfinished)} parts are unfinished")
