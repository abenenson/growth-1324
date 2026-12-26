"""Checks shared by producers and the final collector. No subprocesses here."""

from collections import Counter
import hashlib
import json
import math
import re
from pathlib import Path

from plan import OVERVIEWS, PLUGINS, STAGES, require

MIB = 1 << 20
GIB = 1 << 30
PACKED_LIMIT = 6 * GIB
EXPANDED_LIMIT = 12 * GIB
GROUP_SIZE = 16
GROUPS = 4
ARCHIVE = "delta.tar.gz"
INBOX = Path(".lake/ci-transfer")
FINAL_FILES = {"submitted.tsv", "accepted.tsv", "receipts.json", "check.log"}


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def digest(value):
    return hashlib.sha256(encode(value)).hexdigest()


def file_hash(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_record(path):
    raw = path.read_bytes()
    data = json.loads(raw)
    # Also refuses duplicate JSON keys and truncated files.
    require(raw == encode(data), f"noncanonical record {path}")
    return data


def exact_jobs(found, expected):
    require(len(found) == len(expected) and set(found) == set(expected),
            f"wrong job set {set(found) ^ set(expected)}")


def check_rows(rows, assigned, prints, order):
    eligible = assigned - OVERVIEWS
    todo = [name for name in order if name in eligible]
    require([r[0] for r in rows] == todo, "missing, duplicate, foreign or reordered replay")
    for row in rows:
        name, *rest = row
        own, transitive = prints[name]
        require(len(rest) == 6 and rest[:4] == [*own, transitive], f"changed replay inputs {name}")
        seconds, rss = rest[4:]
        require(re.fullmatch(r"[0-9]+\.[0-9]", seconds) and math.isfinite(float(seconds))
                and re.fullmatch(r"[0-9]+", rss), f"invalid replay measurements {name}")


def object_parts(names, prints):
    expected = {}
    for m in names:
        stem = "lib/lean/" + m.replace(".", "/")
        for suffix, value in zip((".olean", ".olean.server", ".olean.private"), prints[m][0], strict=True):
            if value != "-":
                expected[stem + suffix] = value
    return expected


def validate(records, expected, identity, groups, needs, prints, order):
    """Recompute the dependency chain, object hashes and replay domain from the tree."""
    exact_jobs(list(records), expected)
    for job in groups:
        if job not in expected:
            continue
        record = records[job]
        require(record["job"] == job and record["identity"] == identity, f"foreign record {job}")
        parents = {p: digest(records[p]) for p in needs[job]}
        require(record["inputs"] == parents, f"predecessor mismatch {job}")
        names = [m for m in order if m in groups[job]]
        require(record["built"] == names, f"build coverage {job}")
        parts = {k: v[1] for k, v in record["files"].items()
                 if k.endswith((".olean", ".olean.server", ".olean.private"))}
        require(parts == object_parts(names, prints), f"wrong object ownership {job}")
        exceptions = {m: prints[m][0] for m in groups[job] & OVERVIEWS}
        require(record["overviews"] == exceptions, f"changed overview {job}")
        check_rows(record["rows"], groups[job], prints, order)


def complete(records, groups, needs, identity, prints, order):
    """Only the complete collection can be turned into a replay file."""
    exact_jobs([m for r in records.values() for m in r["built"]], set(order))
    validate(records, set(groups), identity, groups, needs, prints, order)
    all_rows = [row for r in records.values() for row in r["rows"]]
    by_name = {r[0]: r for r in all_rows}
    exact_jobs([r[0] for r in all_rows], set(order) - OVERVIEWS)
    exact_jobs([m for r in records.values() for m in r["overviews"]], OVERVIEWS)
    require(set(prints) == set(order), "incomplete object tree")
    return [by_name[m] for m in order if m not in OVERVIEWS]


def inventory(root):
    files = {}
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), f"link in build {path}")
        if not path.is_dir():
            require(path.is_file(), f"special file {path}")
            files[path.relative_to(root).as_posix()] = [path.stat().st_size, file_hash(path)]
    return files


def verify_files(root, files):
    for name, (size, expected) in files.items():
        path = root / name
        require(path.is_file() and not path.is_symlink()
                and path.stat().st_size == size and file_hash(path) == expected, f"changed file {name}")


def checked_paths(files, seen):
    for name, (size, sha) in files.items():
        path = Path(name)
        require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name
                and path.parts[0] in {"lib", "ir", "bin"} and name not in seen
                and isinstance(size, int) and size >= 0 and re.fullmatch(r"[0-9a-f]{64}", sha),
                f"unsafe or repeated object path {name}")
    seen.update(files)


def restore_peak(records):
    """All archives arrive first. Expand one at a time in receive() order."""
    occupied = sum(r["compressed"] for r in records.values())
    peak = occupied
    for job in sorted(records):
        r = records[job]
        occupied += sum(size + 8192 for size, sha in r["files"].values())
        peak = max(peak, occupied)
        occupied -= r["compressed"]
    return peak

def check_plan(kind, groups, needs):
    """Any change in the reviewed schedule needs an explicit review of these budgets."""
    require(Counter(kind.values()) == {"module": 2647, "plain": 2158}, "library kinds changed")
    require(len(set(kind) - OVERVIEWS) == 4801, "review replay coverage")
    require(Counter(m for group in groups.values() for m in group) == Counter(set(kind)),
            "review build partition")
    require(PLUGINS <= groups["base"] and needs["library"] == set(groups) - {"library"},
            "review plugin owners or collector inputs")
    for stage, count, size in zip(STAGES, (1, 2, 3, 41, 2, 1), (389, 1073, 255, 2429, 653, 6), strict=True):
        wave = [g for job, g in groups.items() if job.split("-")[0] == stage]
        require(len(wave) == count and sum(map(len, wave)) == size, f"review stage {stage}")


def products(job, record, names, kind):
    """Require all object parts and traces, including both shared plugins in the base."""
    expected = set()
    for m in names:
        stem = "lib/lean/" + m.replace(".", "/")
        expected.add(stem + ".olean")
        if kind[m] == "module":
            expected.update((stem + ".olean.private", stem + ".olean.server"))
        require(stem + ".trace" in record["files"], f"missing trace {m}")
    files = record["files"]
    require({p for p in files if p.endswith((".olean", ".olean.private", ".olean.server"))}
            == expected, f"wrong object set {job}")
    for name in PLUGINS:
        lib = "lib/lean/Growth1324_" + name.replace(".", "_") + ".so"
        require((lib in files) == (job == "base"), f"wrong plugin owner {name}")


def coordinates(job, record, identity):
    require(re.fullmatch("[a-z][a-z0-9-]*", job) and job != "library", "invalid producer")
    require(record["job"] == job and record["identity"] == identity, "foreign receipt")
    require(type(record["compressed"]) is int and 0 < record["compressed"] <= GIB,
            f"review archive size {job}")
    require(re.fullmatch("[0-9a-f]{64}", record["archive"]), "invalid archive hash")
    # digest(identity) includes repository, commit, tree, run, attempt, pins and graph.
    key = f"build-v2-linux-x64-{digest(identity)}-{job}-{record['archive']}"
    return {"key": key, "path": (INBOX / job / ARCHIVE).as_posix()}


def index(records, expected, identity, groups, needs, kind, order):
    exact_jobs(list(records), expected)
    seen, items = set(), []
    for job in sorted(records):
        r = records[job]
        items.append(coordinates(job, r, identity))
        require(r["inputs"] == {p: digest(records[p]) for p in needs[job]}, f"wrong parents {job}")
        require(r["built"] == [m for m in order if m in groups[job]], f"wrong build {job}")
        checked_paths(r["files"], seen)
        products(job, r, groups[job], kind)
    require(len(items) <= GROUP_SIZE * GROUPS, "too many cache entries")
    packed = sum(r["compressed"] for r in records.values())
    expanded = sum(size for r in records.values() for size, _ in r["files"].values())
    require(packed <= PACKED_LIMIT and expanded <= EXPANDED_LIMIT, "review transfer budget")
    # The cache action may stage a second copy while restoring the archive.
    peak = max(restore_peak(records), (205 * packed + 99) // 100)
    outputs = {}
    for i in range(0, len(items), GROUP_SIZE):
        batch = items[i:i + GROUP_SIZE]
        batch.extend([{"key": "", "path": ""}] * (GROUP_SIZE - len(batch)))
        outputs[f"group{i // GROUP_SIZE}"] = encode(batch).decode()
    return peak, outputs


def artifact_budget(job):
    if job == "library":
        return 64 * MIB
    return (2 if job.startswith("parts-") else 6) * MIB


def check_artifact(folder, job):
    wanted = FINAL_FILES if job == "library" else {"record.json"}
    exact_jobs([p.name for p in folder.iterdir()], wanted)
    for p in folder.iterdir():
        require(not p.is_symlink() and p.is_file() and p.stat().st_size > 0, "bad evidence file")
    require(sum((folder / name).stat().st_size for name in wanted) <= artifact_budget(job),
            f"review report size {job}")
