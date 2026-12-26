"""Partition the checked import graph. Names and edges come from this checkout."""

from collections import Counter

PLUGINS = {"Growth1324.Shared.RawNat", "Growth1324.Shared.TableCommands"}
OVERVIEWS = {"Growth1324", "Growth1324.Upper", "Growth1324.Lower", "Growth1324.Shared"}
TARGETS = ["Growth1324", "Verify", "Tests", "SerialTests", "LargeTests", "LabelTests", "CloseTests"]
STAGES = ("base", "common", "prepare", "parts", "bounds", "library")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def ancestors(edges, names):
    seen = set(names)
    pending = list(seen)
    while pending:
        for other in edges[pending.pop()]:
            if other not in seen:
                pending.append(other)
                seen.add(other)
    return seen


def schedule(edges):
    """Return ordered job -> module sets, and job -> all prerequisite jobs."""
    library = set(edges)
    require(ancestors(edges, ["Growth1324"]) == library, "unreachable modules")
    require(OVERVIEWS | PLUGINS <= library, "review the roots and plugins")
    result = {}

    def put(job, group):
        require(group and job not in result, f"empty or repeated job {job}")
        result[job] = group

    # Big families are antichains. Round robin spreads slow neighbouring parts.
    widths = {"Slope": 16, "Quotes": 2, "Chart": 5, "Rows.Chunks": 10, "Payments": 3}
    lower = ["Slope", "Quotes", "Chart", "Pages", "Sites", "Bills", "Sources", "KeptSums"]
    upper = ["Rows.Chunks", "Payments", "Keys", "Contours", "Copies", "Ranges", "Sites"]
    groups = {}
    for side, families in [("Lower", lower), ("Upper", upper)]:
        for family in families:
            prefix = f"Growth1324.{side}.Data.Facts.{family}."
            names = {m for m in library if m.startswith(prefix)}
            key = side[0] + family
            require(names, f"review {prefix}")
            groups[key] = names

    inputs = {k: ancestors(edges, g) - g for k, g in groups.items()}
    uses = Counter(x for g in inputs.values() for x in g)
    common = {m for m, n in uses.items() if n >= 2}
    # Build both native plugins once. Every branch inherits that same base.
    base = ancestors(edges, PLUGINS | {m for m in common if
                     ".Upper." not in m and (".Lower." not in m or uses[m] >= 4)})
    put("base", base)
    for side in ["Lower", "Upper"]:
        put("common-" + side.lower(), {m for m in common - base if f".{side}." in m})

    def private_inputs(keys):
        return set.union(*(inputs[k] for k in keys)) - common - base

    put("prepare-slope", private_inputs(["LSlope"]))
    put("prepare-chart", private_inputs(["LQuotes", "LChart"]))
    put("prepare-upper", private_inputs(["URows.Chunks", "UPayments", "UKeys"]))
    for key, names in groups.items():
        if key[1:] in widths:
            width = widths[key[1:]]
            for i in range(width):
                put(f"parts-{key[1:].lower().replace('.', '-')}-{i:02d}", set(sorted(names)[i::width]))
    put("parts-keys", groups["UKeys"])
    for suffix, keys in [
        ("contours", ["UContours", "UCopies"]),
        ("ranges", ["URanges", "USites"]),
        ("pages", ["LPages", "LBills", "LSources"]),
        ("sites", ["LSites", "LKeptSums"]),
    ]:
        put("parts-" + suffix, private_inputs(keys) | set.union(*(groups[k] for k in keys)))

    remaining = library - set.union(*result.values())
    for side in ["Lower", "Upper"]:
        put("bounds-" + side.lower(), {m for m in remaining if m.split(".")[1:2] == [side]})
    put("library", library - set.union(*result.values()))

    # Forbid overlaps, incomplete schedules and edges within a parallel wave.
    require(Counter(m for names in result.values() for m in names) == Counter(library),
            "build partition differs from the library")
    owner = {m: j for j, g in result.items() for m in g}
    needs = {}
    for job, group in result.items():
        parents = {owner[m] for name in group for m in edges[name]} - {job}
        if job != "base":
            parents.add("base")
        for p in parents:
            require(STAGES.index(p.split("-")[0]) < STAGES.index(job.split("-")[0]),
                    f"{job} needs {p} in an earlier wave")
        needs[job] = parents.union(*(needs[p] for p in parents))
    require(needs["library"] | {"library"} == set(result), "missing predecessor")
    return result, needs
