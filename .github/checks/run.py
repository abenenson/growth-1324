"""Run one hosted job. Nothing from a different workflow attempt is reusable."""

import graphlib
import gzip
import os
import re
import runpy
import shutil
import subprocess
import sys
import tarfile
import threading
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

import evidence as ev
from plan import OVERVIEWS, PLUGINS, STAGES, TARGETS, require, schedule

rp = SimpleNamespace(**runpy.run_path(str(ROOT / "scripts/replay")))
cf = rp.check_files
BUILD = ROOT / ".lake/build"
TEMP = Path(os.environ["RUNNER_TEMP"])
INBOX = ROOT / ev.INBOX
RECEIPTS = TEMP / "receipts"
OUT = TEMP / "outgoing"
GIB = ev.GIB
WRITER = ".github/checks/run.py"
BUILT = re.compile(r"\bBuilt ((?:Growth1324|Verify|Tests)(?:\.[\w'!?]+)*)(?=\s|$)")


def run(*args, last=None, built=None):
    proc = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = proc.stdout
    print(text, end="", flush=True)
    proc.check_returncode()
    require("PANIC at" not in text, "panic")
    if built is not None:
        require(BUILT.findall(text) == built, f"unexpected build events, expected {built}")
    if last is not None:
        require(text.splitlines()[-1].startswith(last), f"missing {last}")
    return text


def clean():
    commit = rp.clean_commit()
    require(commit == os.environ["GITHUB_SHA"], "wrong commit")
    return commit


def check_space(needed=0):
    free = shutil.disk_usage(ROOT).free
    print(f"{free / GIB:.2f} GiB free, {needed / GIB:.2f} GiB planned", flush=True)
    require(free >= needed + 2 * GIB, "insufficient disk including 2 GiB reserve")


def context(groups, edges):
    # Bind the actual installed checker and compiled dependencies as well as the pins.
    executable = Path(subprocess.check_output(["elan", "which", "lean"], text=True).strip())
    prefix = executable.parent.parent
    hashes = {}
    locations = {"toolchain": prefix / "lib/lean"}
    for package in (ROOT / ".lake/packages").iterdir():
        lib = package / ".lake/build/lib/lean"
        if lib.is_dir():
            locations[package.name] = lib
    require("mathlib" in locations, "no Mathlib cache")
    for key, lib in locations.items():
        for p in lib.rglob("*"):
            if p.name.endswith((".olean", ".olean.private", ".olean.server", ".ir", ".so")):
                hashes[key + "/" + str(p.relative_to(lib))] = ev.file_hash(p)
    return dict(commit=clean(), tree=rp.git("rev-parse", "HEAD^{tree}").strip(),
                repository=os.environ["GITHUB_REPOSITORY"], run=os.environ["GITHUB_RUN_ID"],
                attempt=os.environ["GITHUB_RUN_ATTEMPT"], dag=ev.digest(edges),
                plan=ev.digest({j: sorted(g) for j, g in groups.items()}),
                pins={f: ev.file_hash(ROOT / f) for f in
                      ("lean-toolchain", "lake-manifest.json", "lakefile.toml", "data/modules.tsv",
                       "data/MANIFEST.tsv", "scripts/check.sh", "scripts/replay")},
                dependencies=ev.digest(hashes),
                binaries={x: ev.file_hash(prefix / "bin" / x) for x in ("lean", "lake", "leanchecker")})


def plan(out, groups, needs):
    for wave in STAGES:
        jobs = []
        for job in groups:
            if job.split("-")[0] != wave:
                continue
            # download-artifact uses a minimatch pattern within the current run.
            inputs = sorted(needs[job])
            pattern = "{" + ",".join(inputs) + "}" if len(inputs) > 1 else "".join(inputs)
            jobs.append(dict(job=job, pattern=pattern))
        require(0 < len(jobs) <= 256, "matrix size")
        print(wave + "=" + ev.encode({"include": jobs}).decode(), file=out)


def cache():
    sources = [*cf.library_files().values(), *cf.lean_files("Tests").values(), ROOT / "Verify.lean"]
    roots = sorted({m for p in sources for m, _ in cf.Source(p).imports if m.startswith("Mathlib.")})
    require(roots, "missing import roots")
    # Download only the transitive Mathlib imports, never project outputs.
    run("lake", "exe", "cache", "get", *roots)
    require(not BUILD.exists() or not any(BUILD.iterdir()), "project build already populated")
    clean()
    check_space(2 * GIB)


def receipts(expected):
    prefix = "receipt-" + os.environ["GITHUB_RUN_ATTEMPT"] + "-"
    folders = {p.name: p for p in RECEIPTS.iterdir()} if RECEIPTS.exists() else {}
    # A single receipt can arrive without an enclosing artifact directory.
    # Its job, identity and inputs are checked before any cache restore.
    if len(expected) == 1 and set(folders) == {"record.json"}:
        folders = {prefix + next(iter(expected)): RECEIPTS}
    ev.exact_jobs(list(folders), {prefix + j for j in expected})
    records = {}
    for job in sorted(expected):
        folder = folders[prefix + job]
        require(folder.is_dir() and not folder.is_symlink(), "bad receipt directory")
        ev.check_artifact(folder, job)
        records[job] = ev.read_record(folder / "record.json")
    return records


def output(values):
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        for key, value in values.items():
            require("\n" not in value and "\r" not in value, "invalid step output")
            print(f"{key}={value}", file=out)


def budget(job, kind, edges, groups, needs):
    require(TEMP.stat().st_dev == ROOT.stat().st_dev, "review split filesystems")
    require(not INBOX.exists() and not INBOX.is_symlink(), "pre-existing cache directory")
    records = receipts(needs[job])
    peak, entries = ev.index(records, needs[job], context(groups, edges), groups, needs, kind, edges)
    # Generated tables, new outputs and reserve are extra.
    check_space(peak + 5 * GIB)
    output(entries)


def receive(job, identity, kind, edges, groups, needs):
    expected = needs[job]
    records = receipts(expected)
    ev.index(records, expected, identity, groups, needs, kind, edges)
    require(not INBOX.is_symlink(), "linked cache directory")
    folders = {p.name: p for p in INBOX.iterdir()} if INBOX.exists() else {}
    ev.exact_jobs(list(folders), expected)
    seen = set()
    require(not BUILD.exists() or not any(BUILD.iterdir()), "project build not empty")
    BUILD.mkdir(parents=True, exist_ok=True)
    for parent in sorted(expected):
        folder = folders[parent]
        require(folder.is_dir() and not folder.is_symlink(), "bad archive directory")
        ev.exact_jobs([p.name for p in folder.iterdir()], {ev.ARCHIVE})
        record = records[parent]
        archive = folder / ev.ARCHIVE
        require(archive.is_file() and not archive.is_symlink()
                and archive.stat().st_size == record["compressed"]
                and ev.file_hash(archive) == record["archive"], "wrong archive")
        files = record["files"]
        ev.checked_paths(files, seen)
        check_space(sum(pair[0] for pair in files.values()) + len(files) * 8192 + 3 * GIB)
        # Never overlay an earlier file. Each archive must match its receipt exactly.
        with gzip.open(archive, "rb") as stream:
            with tarfile.open(fileobj=stream, mode="r|") as tar:
                for name in sorted(files):
                    item = tar.next()
                    require(item is not None and item.isfile() and not item.issparse()
                            and item.name == name and item.size == files[name][0], "bad archive entry")
                    dest = BUILD / name
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    with tar.extractfile(item) as source, dest.open("xb") as target:
                        shutil.copyfileobj(source, target)
                    dest.chmod(item.mode & 0o755)
                    os.utime(dest, (item.mtime, item.mtime))
                require(tar.next() is None, "extra archive entry")
            while block := stream.read(1 << 20):
                require(not block.strip(b"\0"), "bad archive ending")
        ev.verify_files(BUILD, files)
        archive.unlink()
    return records, seen


def send(record, identity):
    files, job = record["files"], record["job"]
    archive = INBOX / job / ev.ARCHIVE
    archive.parent.mkdir(parents=True)
    check_space(sum(pair[0] for pair in files.values()) + len(files) * 4096 + 2 * GIB)
    with tarfile.open(archive, "x:gz", compresslevel=1, dereference=True) as tar:
        for name in sorted(files):
            tar.add(BUILD / name, arcname=name, recursive=False)
    ev.verify_files(BUILD, files)
    record["archive"] = ev.file_hash(archive)
    record["compressed"] = archive.stat().st_size
    entry = ev.coordinates(job, record, identity)
    check_space((105 * record["compressed"] + 99) // 100 + 2 * GIB)
    OUT.mkdir()
    (OUT / "record.json").write_bytes(ev.encode(record))
    print("Delta bytes", record["compressed"])
    output(entry)


def subset(kind, edges, names):
    return ({m: kind[m] for m in names}, {m: v for m, v in edges.items() if m in names})


def objects(kind, edges, extra=None):
    require(not rp.missing_or_extra(kind), "bad object parts")
    all_kinds = kind | (extra or {})
    expected = {rp.compiled(m, suffix) for m, k in all_kinds.items() for suffix in rp.PARTS[k]}
    actual = {p for p in rp.OBJECTS.rglob("*") if p.name.endswith(tuple(rp.PARTS["module"]))}
    require(expected == actual, "unexpected or missing object")
    return rp.fingerprints(kind, edges)


def build(names, plugins=False):
    for i, m in enumerate(names):
        if i % 25 == 0:
            check_space()
        require(not rp.compiled(m, ".olean").exists(), f"prebuilt {m}")
        run("lake", "build", "--wfail", "+" + m, built=[m])
        require(rp.compiled(m, ".olean").is_file(), f"no object for {m}")
    if plugins:
        for m in sorted(PLUGINS):
            run("lake", "build", "--wfail", "+" + m + ":dynlib", built=[])


class Failures:
    @staticmethod
    def trouble(*words):
        raise RuntimeError(words)


def replay(assigned, kind, edges, prints):
    before = rp.look(kind)
    rows = []

    def same(m):
        return rp.look(kind) == before and rp.hashes(m, kind[m]) == prints[m][0]

    require(rp.resident(os.getpgrp()) > 0, "memory accounting unavailable")
    todo = assigned - OVERVIEWS
    for m in edges:
        if m in todo:
            result = rp.check(m, (900, 8), same, threading.Event(), threading.Event(), Failures())
            require(result is not None, f"failed replay {m}")
            seconds, peak = result
            rows.append([m, *prints[m][0], prints[m][1], f"{seconds:.1f}", str(peak)])
            print("passed", m, rows[-1][-2:], flush=True)
    require(before == rp.look(kind) and objects(kind, edges) == prints, "changed during replay")
    clean()
    return rows


def worker(job, kind, edges, groups, needs, identity):
    records, seen = receive(job, identity, kind, edges, groups, needs)
    earlier = {m for p in needs[job] for m in groups[p]}
    prior = objects(*subset(kind, edges, earlier))
    ev.validate(records, needs[job], identity, groups, needs, prior, edges)
    names = [m for m in edges if m in groups[job]]
    build(names, plugins=job == "base")
    sub, imports = subset(kind, edges, earlier | groups[job])
    prints = objects(sub, imports)
    require(all(prints[m] == prior[m] for m in prior), "import changed during build")
    before = ev.inventory(BUILD)
    for parent in records.values():
        require(all(before[k] == v for k, v in parent["files"].items()), "parent files changed")
    rows = replay(groups[job], sub, imports, prints)
    require(ev.inventory(BUILD) == before, "build tree changed")
    require(context(groups, edges) == identity, "commit or dependency drift")
    delta = {k: v for k, v in before.items() if k not in seen}
    ev.checked_paths(delta, seen)
    record = dict(job=job, identity=identity, files=delta, built=names, rows=rows,
                  inputs={p: ev.digest(r) for p, r in records.items()},
                  overviews={m: prints[m][0] for m in groups[job] & OVERVIEWS})
    ev.products(job, record, groups[job], kind)
    records[job] = record
    ev.validate(records, needs[job] | {job}, identity, groups, needs, prints, edges)
    if job == "library":
        finish(records, groups, needs, identity, kind, edges, prints)
    else:
        send(record, identity)
    ev.check_artifact(OUT, job)
    output({'completed': job})


def finish(records, groups, needs, identity, kind, edges, prints):
    rows = ev.complete(records, groups, needs, identity, prints, edges)
    require(len(rows) == 4801 and len(prints) == 4805, "incomplete coverage")
    # Compile all positive tests, including support modules, and Verify in this checkout.
    tests = cf.lean_files("Tests")
    require(len(cf.REFUSED) == 6 and cf.REFUSED <= set(tests) and cf.BUILT == TARGETS, "review target set")
    positive = {k: v for k, v in tests.items() if k not in cf.REFUSED}
    positive["Verify"] = ROOT / "Verify.lean"
    graph = {m: sorted({i for i, _ in cf.Source(p).imports if i in positive})
             for m, p in sorted(positive.items())}
    built = list(graphlib.TopologicalSorter(graph).static_order())
    build(built)
    extra = {m: "module" if cf.Source(p).keyword else "plain" for m, p in positive.items()}
    require(objects(kind, edges, extra) == prints, "test or Verify build changed the library")
    test_hashes = {m: rp.hashes(m, k) for m, k in extra.items()}
    assembled = ev.inventory(BUILD)
    for r in records.values():
        require(all(assembled[k] == v for k, v in r["files"].items()), "changed library outputs")
    run("lake", "build", "--no-build", "--rehash", "--wfail", *TARGETS, built=[])
    require(objects(kind, edges, extra) == prints, "rehash changed the library")

    commit = clean()
    path = ROOT / "replay" / (commit + ".tsv")
    require(not path.parent.exists(), "pre-existing replay directory")
    record = rp.Record(path, {m: prints[m] for m in edges if m not in OVERVIEWS}, commit,
                       {m: prints[m][0] for m in OVERVIEWS}, False)
    record.write([rp.BY + WRITER], *rows)
    record.end(rp.PASSED)
    record.file.close()
    OUT.mkdir()
    shutil.copyfile(path, OUT / "submitted.tsv")
    text = run("bash", "scripts/check.sh", built=[])
    end = (f"FULL CHECK PASSED: all 7 steps, for the commit {commit}. In step 7 the modules "
           f"were not checked by scripts/replay but by {WRITER}")
    require(text.splitlines()[-1] == end, "wrong full-check result")
    expected = (f"PASS replay: {len(rows)} modules, all {len(kind)} of the library except the "
                f"{len(OVERVIEWS)} overviews. {len(rows)} of them passed before this run was continued. "
                "The list has 0 lines about failures, stops and withdrawn checks. "
                f"There are 0 other lists of this commit. The list was written by {WRITER}")
    require([line for line in text.splitlines() if line.startswith("PASS replay:")] == [expected],
            "incomplete or disputed replay")
    require(ev.inventory(BUILD) == assembled, "changed build tree after assembly")
    require(objects(kind, edges, extra) == prints and context(groups, edges) == identity, "post-check drift")
    require({m: rp.hashes(m, k) for m, k in extra.items()} == test_hashes, "changed test objects")
    clean()
    shutil.copyfile(path, OUT / "accepted.tsv")
    (OUT / "receipts.json").write_bytes(ev.encode(dict(records=records, tests=test_hashes)))
    (OUT / "check.log").write_text(text)
    print(end)


def main():
    require(Path.cwd() == ROOT and cf.OVERVIEWS == OVERVIEWS, "checkout or overview mismatch")
    require(not (ROOT / "replay").exists(), "old replay data")
    clean()
    job = sys.argv[1]
    if job == "cache":
        return cache()
    kind, edges = rp.read_modules()
    groups, needs = schedule(edges)
    ev.check_plan(kind, groups, needs)
    if job == "budget":
        return budget(sys.argv[2], kind, edges, groups, needs)
    if job == "plan":
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            return plan(out, groups, needs)
    require(job in groups and os.environ["LAKE_ARTIFACT_CACHE"] == "false", "wrong job settings")
    run(sys.executable, "-I", "-B", "scripts/generate", "--jobs", "3", last="PASS: ")
    run(sys.executable, "-I", "-B", "scripts/check_files.py", "tables", last="PASS tables: ")
    run(sys.executable, "-I", "-B", "scripts/generate", "--files", last="PASS: ")
    worker(job, kind, edges, groups, needs, context(groups, edges))


if __name__ == "__main__":
    main()
