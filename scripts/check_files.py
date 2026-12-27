#!/usr/bin/env -S python3 -I -B
"""Checks that need no Lean. scripts/check.sh calls them. See docs/verification.md.

  scripts/check_files.py settings   toolchain, Mathlib revision, compiler options, one library for each file
  scripts/check_files.py text       no unproved step, no new axiom, nothing that goes around the kernel, only byte files of the manifest
  scripts/check_files.py modules    the list of modules, the import lines of all files, the rules of docs/organization.md, and docs/paper-map.md
  scripts/check_files.py tables     the files in raw/ and data/ are exactly those of data/MANIFEST.tsv

It needs Python 3.12 or later and no package. The last line starts with PASS or FAIL. Exit status 1 is a failure.
"""

import json
import re
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOLCHAIN = "leanprover/lean4:v4.36.0"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
# A library with a higher memory limit, and the one its modules are taken from.
LARGE = {"LargeFacts": "Serial", "LargeTests": "SerialTests"}
OVERVIEWS = {"Growth1324", "Growth1324.Shared", "Growth1324.Upper", "Growth1324.Lower"}
# The file with the main theorem. A listed file is `supplementary` if this one does not need it.
RESULTS = ["Growth1324.GrowthRate"]
# The compiler has to refuse these files, so no library may hold them. scripts/check_refusals.py runs them.
REFUSED = {"Tests.RefusedTerms", "Tests.Rejects.GuardProbe", "Tests.Rejects.WrongTerms", "Tests.Lower.Join.RefusedRows",
           "Tests.Lower.Rejects.Runs", "Tests.Lower.Rejects.StoredSums"}
# A folder shows at most twelve names. These are the exceptions.
WIDE = {"Growth1324/Lower/Finite", "Growth1324/Lower/Data/Facts"}
NUMBERED = re.compile(r"(?:Part|Site)\d+")
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|_unsafe_rec|extern|implemented_by|ofReduceBool|ofReduceNat|trustCompiler|"
                       r"skipKernelTC|(?:relaxedAutoImplicit|autoImplicit)\s+true)\b")
# The files outside the library that have the word `partial`. Those of the library stand in `commandModules` of Verify.lean.
PARTIAL = {"Tests.Support.Shared.Refuses", "Verify"}
# The only files that may read other files. The first three define the commands of BYTES, and Verify.lean reads a list.
READERS = {"Growth1324.Lower.Finite.Rates.StoredBlocks", "Growth1324.Shared.RawNat", "Growth1324.Shared.TableCommands", "Verify"}
READ = re.compile(r"\b(?:IO|FS|FilePath|readFile|readBinFile|include_str|include_bytes)\b")
# The commands that read a byte file. The reader files have to define exactly these. The path has to follow at once.
COMMANDS = {"rateBlocks%", "rawNat%", "rawSlice%", "rawBank%", "rawRoot%", "rawWire%", "rawWireFn%", "#observeNat", "#observeTree"}
BYTES, PATH = re.compile("|".join(map(re.escape, sorted(COMMANDS)))), re.compile(r'\s*"([^"\\\n]*)"')
DEFINES = re.compile(r"\b(?:elab|syntax|macro)\b")
# What scripts/check.sh builds in step 5, in this order.
BUILT = ["Growth1324", "Verify", "Tests", "SerialTests", "LargeTests", "LabelTests", "CloseTests"]
# What the reader of comments and strings looks at. Everything before the next such character is plain code.
PLAIN = re.compile(r"[^\-/r\"']+")
BLOCK, RAW = re.compile(r"/-|-/"), re.compile(r'r(#*)"')
CHARACTER = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
# This reads more than Lean accepts, so that a wrong line is found and not passed over. Lean 4.36 accepts these WORDS before a
# name, and only `import` in a file without the line `module`.
IMPORT = re.compile(r"\s*((?:(?:public|private|meta)\s+)*)import\s+((?:all\s+)*)(\S+)")
WORDS = {"import", "public import", "meta import", "public meta import", "import all", "meta import all"}
NAME = re.compile(r"(?!(?:all|import|public|private|meta|module|prelude)\b)[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*")

# A declaration with its name, or a line that opens or closes a namespace or a section.
DECLARES = re.compile(r"(?<![\w.'])(?:(namespace|section|mutual|end)\b[ \t]*([\w.'!?]*)|"
                      r"(?:theorem|lemma|def|abbrev|structure|class|inductive|opaque)\s+([^\s(){}\[\]:,]+))")
MAP = ["Paper", "File", "Declaration", "What Lean states differently, or assumes"]


def code_only(text):
    """The text with comments, strings and character literals replaced by spaces. Block comments nest."""
    out, i, n = [], 0, len(text)
    while i < n:
        if m := PLAIN.match(text, i):
            out.append(m[0])
            i = m.end()
            continue
        inside = i and (text[i - 1].isalnum() or text[i - 1] in "_'.!?")
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
        elif text.startswith("/-", i):
            depth, j = 1, i + 2
            while depth:
                m = BLOCK.search(text, j)
                if not m:
                    raise ValueError("a comment has no end")
                depth, j = depth + (1 if m[0] == "/-" else -1), m.end()
        elif not inside and (m := RAW.match(text, i)):
            j = text.index('"' + m[1], m.end()) + 1 + len(m[1])
        elif text[i] == '"':
            j = i + 1
            while text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            j += 1
        elif not inside and (m := CHARACTER.match(text, i)):
            j = m.end()
        else:
            out.append(text[i])
            i += 1
            continue
        out.append(re.sub(r"[^\n]", " ", text[i:j]))
        i = j
    return "".join(out)


class Source:
    """A Lean file: does it use the module system, what does it import, and is there anything else in it?"""

    def __init__(self, path):
        self.code = code_only(path.read_text(encoding="utf-8"))
        m = re.compile(r"\s*module\b").match(self.code)
        self.keyword, at = bool(m), m.end() if m else 0
        if m := re.compile(r"\s*prelude\b").match(self.code, at):
            at = m.end()
        self.imports = []
        while m := IMPORT.match(self.code, at):
            self.imports.append((m[3], " ".join([*m[1].split(), "import", *m[2].split()])))
            at = m.end()
        self.body = self.code[at:].strip()


def module(path):
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def lean_files(*folders):
    paths = [p for f in folders for p in sorted((ROOT / f).rglob("*.lean"))]
    return {module(p): p for p in paths}


def library_files():
    return {"Growth1324": ROOT / "Growth1324.lean", **lean_files("Growth1324")}


def settings():
    bad = []
    if (ROOT / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        bad.append(f"lean-toolchain is not {TOOLCHAIN}")
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    needed = config.get("require", [])
    if [(r.get("name"), r.get("rev")) for r in needed] != [("mathlib", MATHLIB)]:
        bad.append(f"lakefile.toml does not require Mathlib {MATHLIB} and nothing else")
    locked = {p["name"]: p["rev"] for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]}
    if locked.get("mathlib") != MATHLIB:
        bad.append("lake-manifest.json has another Mathlib revision")
    if config.get("leanOptions") != {"autoImplicit": False} or config.get("moreLeanArgs") != ["-DautoImplicit=false"]:
        bad.append("lakefile.toml does not switch autoImplicit off for the whole package")
    allowed = re.compile(r"-DElab\.async=false|--plugin=\.lake/build/lib/lean/Growth1324_Growth1324_Shared_(?:TableCommands|RawNat)\.so")
    for lib in config["lean_lib"]:
        if set(lib) - {"name", "globs", "needs", "moreLeanArgs", "weakLeanArgs"}:
            bad.append(f"library {lib['name']} has a setting that this check does not know")
        limits = ([], ["-M", "3500"]) if lib["name"] not in LARGE else (["-M", "6000"],)
        if not all(allowed.fullmatch(a) for a in lib.get("moreLeanArgs", [])) or lib.get("weakLeanArgs", []) not in limits:
            bad.append(f"library {lib['name']} has another compiler argument")
    # `Growth1324` may build every module of the library. All other files are named by exactly one library. A library with a
    # higher memory limit takes its modules from another one that stands before it.
    globs = [(lib["name"], g) for lib in config["lean_lib"] for g in lib.get("globs", [])]
    counts = {}
    for m in [*library_files(), *lean_files("Tests")]:
        hits = [name for name, g in globs if (m.startswith(g[:-1]) if g.endswith(".+") else m == g)]
        if len(hits) == 2 and LARGE.get(hits[1]) == hits[0]:
            del hits[0]
        if len(hits) != (1 if m.startswith("Tests.") and m not in REFUSED else 0) and not (m.startswith("Growth1324.") and len(hits) == 1):
            bad.append(f"{m} is named by the libraries {hits}")
        for name in hits:
            counts[name] = counts.get(name, 0) + 1
    if empty := sorted({name for name, _ in globs} - set(counts)):
        bad.append(f"libraries without a file: {empty}")
    if unbuilt := sorted({name for name, g in globs if g.startswith("Tests.")} - set(BUILT)):
        bad.append(f"step 5 does not build the tests in {unbuilt}")
    builds = re.findall(r"(?m)^[^#\n]*\blake\s+build\b([^|\n]*)", (ROOT / "scripts" / "check.sh").read_text())
    if [b.split() for b in builds] != [["--wfail", *BUILT, "2>&1"]]:
        bad.append(f"scripts/check.sh does not build exactly {' '.join(BUILT)}, once and with --wfail")
    return bad, f"toolchain, Mathlib revision and options agree, {len(counts)} libraries with special options or tests"


def verify_list(name):
    """The entries of a list of modules in Verify.lean. An entry is a name, or a name with `true` or `false`."""
    m = re.search(rf"(?m)^def {name} : List .* :=\n((?:  .*\n)+)", code_only((ROOT / "Verify.lean").read_text(encoding="utf-8")))
    return re.findall(r"`([\w.]+)(?:, (true|false))?", m[1]) if m else []


def commands(whole, code):
    """The commands that a file defines and that take a string, which may be a path."""
    found = set()
    for hit in DEFINES.finditer(code):
        end = code.find("=>", hit.end())
        end = len(code) if end < 0 else end
        if re.search(r"\bstr\b", code[hit.end():end]):
            name = re.compile(r'"([^"]*)"').search(whole, hit.end(), end)
            found.add(name[1].strip() if name else "without a name")
    return found


def text():
    bad, count, partial, read, defined = [], 0, set(), set(), set()
    manifest = {line.split("\t")[0] for line in (ROOT / "data" / "MANIFEST.tsv").read_text().split("\n")[1:-1]}
    for m, p in {**library_files(), **lean_files("Tests"), "Verify": ROOT / "Verify.lean"}.items():
        count += 1
        whole = p.read_text(encoding="utf-8")
        code = code_only(whole)

        def report(hit, what):
            bad.append(f"{p.relative_to(ROOT)}:{code.count(chr(10), 0, hit.start()) + 1}: {what}")

        for hit in FORBIDDEN.finditer(code):
            report(hit, hit[0])
        if re.search(r"\bpartial\b", code):
            partial.add(m)
        if m in READERS:
            defined |= commands(whole, code)
        elif hit := READ.search(code):
            report(hit, f"{hit[0]}, but this file must not read other files")
        for hit in BYTES.finditer(code):
            path = PATH.match(whole, hit.end())
            if not path or path[1] not in manifest:
                report(hit, f"{hit[0]} reads {path[1] if path else 'something'}, which is not in data/MANIFEST.tsv")
            else:
                read.add(path[1])
    bad += [f"the command {c} takes a string, and COMMANDS does not name it" for c in sorted(defined - COMMANDS)]
    bad += [f"COMMANDS names {c}, and no reader file defines it" for c in sorted(COMMANDS - defined)]
    # Lean itself adds partial copies to recursive definitions. Verify.lean tests those. Here it is about the word.
    allowed = PARTIAL | {m for m, _ in verify_list("commandModules")}
    bad += [f"{m} has the word `partial` and is not listed for it" for m in sorted(partial - allowed)]
    bad += [f"{m} is listed for the word `partial` and does not have it" for m in sorted(allowed - partial)]
    return bad, (f"{count} files have no unproved step, no new axiom and no way around the kernel. "
                 f"{len(partial)} have a partial function. The {len(read)} byte files that they name are in the manifest")


def headers(source):
    """Mistakes in the import lines that Lean would find only when it builds the file."""
    bad = []
    for m, s in sorted(source.items()):
        if re.search(r"(?<!«)\bimport\b", s.body):
            bad.append(f"{m} has the word `import` after its import lines, or an import line without a name")
        for i, words in s.imports:
            if words not in WORDS or not NAME.fullmatch(i):
                bad.append(f"{m} writes `{words} {i}`, which Lean does not accept")
            elif words != "import" and not s.keyword:
                bad.append(f"{m} has no line `module`, so it must not write `{words} {i}`")
            if i.split(".")[0] in ("Growth1324", "Tests", "Verify"):
                if i not in source:
                    bad.append(f"{m} imports {i}, which is not there")
                elif s.keyword and not source[i].keyword:
                    bad.append(f"{m} uses the module system and imports {i}, which does not")
    return bad


def declared(code):
    """The full names of the declarations in the code of a file."""
    found, inside = set(), []
    for word, name, own in DECLARES.findall(code):
        if word == "end":
            del inside[-1:]
        elif word:
            inside.append(name if word == "namespace" else "")
        else:
            found.add(".".join([*filter(None, inside), own]))
    return found


def paper_map(source):
    """What is wrong with docs/paper-map.md. Each file has to exist, and each name has to be declared in a file of its row."""
    lines = [line for line in (ROOT / "docs" / "paper-map.md").read_text(encoding="utf-8").splitlines() if line.startswith("|")]
    rows = [[cell.strip() for cell in line.strip("|").split("|")] for line in lines]
    if rows[:1] != [MAP] or any(len(r) != 4 for r in rows) or len(rows) < 3:
        return ["docs/paper-map.md has no table with the four columns"], 0
    bad, count, names = [], 0, {}

    def have(place):
        """Library files are relative to Growth1324/. Paper tests use their full path."""
        prefix = "" if place.startswith("Tests/Paper/") else "Growth1324."
        m = prefix + place.replace("/", ".")
        if m in source and m not in names:
            names[m] = declared(source[m].code)
        elif m not in source:
            bad.append(f"docs/paper-map.md, {title}: there is no file {place}")
        return names.get(m, set())

    def find(name, there, where):
        if not any(d == name or d.endswith("." + name) for d in there):
            bad.append(f"docs/paper-map.md, {title}: {name} is not declared in {where}")

    remarks = []
    for title, *cells in rows[2:]:
        if title.startswith("**") and not any(cells):
            continue
        count += 1
        places, wanted, words = (re.findall(r"`([^`]+)`", cell) for cell in cells)
        if not places or not wanted:
            bad.append(f"docs/paper-map.md, {title}: there is no file or no declaration")
        there = set().union(*map(have, places))
        for name in wanted:
            find(name, there, " or ".join(places))
        remarks.append((title, [w for w in words if "/" not in w]))
        for place in words:
            if "/" in place:
                have(place)
    everything = set().union(*names.values())
    for title, words in remarks:
        for name in words:
            find(name, everything, "any file of the table")
    return bad, count


def modules():
    bad, files = [], library_files()
    lines = (ROOT / "data" / "modules.tsv").read_text().split("\n")
    if lines[0].split("\t") != ["module", "kind", "imports", "condition"] or lines[-1] != "":
        return ["data/modules.tsv: the first or the last line is wrong"], ""
    rows = [line.split("\t") for line in lines[1:-1]]
    listed = {r[0]: r for r in rows}
    if any(len(r) != 4 for r in rows) or len(listed) != len(rows):
        return ["data/modules.tsv: a line has not four columns, or a module stands there twice"], ""
    bad += [f"{m} is listed and there is no such file" for m in sorted(set(listed) - set(files))]
    bad += [f"{m} is not listed in data/modules.tsv" for m in sorted(set(files) - set(listed))]
    if bad:
        return bad, ""
    source = {m: Source(p) for m, p in files.items()}
    own = {m: [i for i, _ in s.imports if i.split(".")[0] == "Growth1324"] for m, s in source.items()}
    outside = {**lean_files("Tests"), "Verify": ROOT / "Verify.lean"}
    bad += headers({**source, **{m: Source(p) for m, p in outside.items()}})

    def reach(roots):
        found, todo = set(), list(roots)
        while todo:
            m = todo.pop()
            if m in own and m not in found:
                found.add(m)
                todo += own[m]
        return found

    for m, s in sorted(source.items()):
        _, kind, imports, condition = listed[m]
        bad += [f"{m} imports {i}, which is a test" for i, _ in s.imports if i.split(".")[0] in ("Tests", "Verify")]
        if kind not in ("statement", "overview", "proof", "codec", "table", "facts") or (kind == "overview") != (m in OVERVIEWS):
            bad.append(f"{m}: {kind} is not its kind")
        if imports != ("module" if s.keyword else "plain"):
            bad.append(f"{m}: the list says {imports}")
        if m in OVERVIEWS and s.body:
            bad.append(f"{m} is an overview and declares something")
        if m not in OVERVIEWS and any(x.startswith(m + ".") for x in files):
            bad.append(f"the name {m} begins the name of another module")
        part = m.split(".")[1:2]
        if part and part[0] in ("Upper", "Lower"):
            others = {"Upper", "Lower"} - set(part)
            bad += [f"{m} imports {i} from another part" for i in own[m] if i.split(".")[1:2] and i.split(".")[1] in others]
    bad += [f"Statement imports {i}" for i, _ in source["Growth1324.Statement"].imports if not i.startswith("Mathlib.")]
    if sorted(verify_list("overviews")) != sorted((m, "true" if source[m].keyword else "false") for m in OVERVIEWS):
        bad.append("Verify.lean does not list the four overviews with the form of their import lines")
    paper_tests = {m: Source(p) for m, p in outside.items() if m.startswith('Tests.Paper.')}
    wrong, results = paper_map({**source, **paper_tests})
    bad += wrong
    bad += [f"import Growth1324 does not reach {m}" for m in sorted(set(files) - reach(["Growth1324"]))]
    used = reach(RESULTS) | OVERVIEWS
    bad += [f"{m}: the condition has to be {'empty' if m in used else 'supplementary'}" for m in sorted(files)
            if listed[m][3] != ("" if m in used else "supplementary")]
    folders = {}
    for p in files.values():
        folders.setdefault(p.parent, set()).add(p.stem)
        for folder in p.parents:
            if folder == ROOT:
                break
            folders.setdefault(folder.parent, set()).add(folder.name)
    for folder, names in sorted(folders.items()):
        shown = {n for n in names if not NUMBERED.fullmatch(n)}
        where = str(folder.relative_to(ROOT))
        if folder != ROOT and len(shown) > 12 and where not in WIDE:
            bad.append(f"{where} shows {len(shown)} names")
        if len(shown) < len(names) and shown - {"Table"}:
            bad.append(f"{where} has {sorted(shown - {'Table'})[:3]} beside numbered parts")
    plain = sum(not s.keyword for s in source.values())
    return bad, f"{len(files)} modules, all listed and all imported by Growth1324. {plain} do not use the module system. docs/paper-map.md has {results} rows"


def tables():
    rows = [line.split("\t") for line in (ROOT / "data" / "MANIFEST.tsv").read_text().split("\n")[1:-1]]
    listed = {r[0]: r for r in rows}
    lists = {"data/MANIFEST.tsv", "data/modules.tsv"}
    disk = {str(p.relative_to(ROOT)) for f in ("raw", "data") for p in (ROOT / f).rglob("*") if p.is_file()} - lists
    bad = [f"{p} is on disk and not in the manifest" for p in sorted(disk - set(listed))]
    absent = {}
    for path, state, table, *_ in listed.values():
        if path not in disk:
            absent[state, table] = absent.get((state, table), 0) + 1
    for (state, table), count in sorted(absent.items()):
        how = "scripts/generate writes them" if state == "generated" else "They are stored in Git, so this clone is not complete"
        bad.append(f"{table}: {count} files are missing. {how}")
    return bad, f"{len(disk)} byte files on disk, the same names as in the manifest"


def main():
    checks = {"settings": settings, "text": text, "modules": modules, "tables": tables}
    if len(sys.argv) != 2 or sys.argv[1] not in checks:
        print(__doc__, file=sys.stderr)
        return 2
    bad, good = checks[sys.argv[1]]()
    for line in bad[:40]:
        print(line)
    if len(bad) > 40:
        print(f"and {len(bad) - 40} more")
    print(f"FAIL {sys.argv[1]}: {len(bad)} problems" if bad else f"PASS {sys.argv[1]}: {good}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
