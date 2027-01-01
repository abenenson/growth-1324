#!/usr/bin/env -S python3 -I -B
"""Checks that need no Lean. scripts/check.sh calls them. See docs/verification.md.

  scripts/check_files.py settings   toolchain, Mathlib revision, compiler options, one library for each file, and what `lake build` builds
  scripts/check_files.py text       no unproved step, no new axiom, nothing that goes around the kernel, and only the two stored tables are read
  scripts/check_files.py modules    the list of modules, the import lines of all files, the rules of docs/organization.md, and docs/paper-map.md
  scripts/check_files.py finished   no open place in the paper, the guides, README.md and CITATION.cff, and a theorem for each numbered result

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
OVERVIEWS = {"Growth1324", "Growth1324.Shared", "Growth1324.Upper", "Growth1324.Lower"}
# These files stand beside a folder of the same name and declare something. No other module may do that.
HEADS = {*(f"Growth1324.Forest.{x}" for x in ("Bundle", "Cuts", "EdgeBound", "Entropy", "Plot", "ProjectedEntropy", "ReflectedEdge",
                                              "RowLaw", "StationaryLower", "Strip", "Trace")),
         *(f"Growth1324.Lower.{x}" for x in ("AlignedTransfer", "BlockRenewal", "DecoratedStacks", "IntegerSplit", "MaskedJoins",
                                             "PositiveCircuit", "RoundedParents", "TreeGaps", "VectorSupport"))}
# The file with the main theorem. A listed file is `supplementary` if this one does not need it.
RESULTS = ["Growth1324.GrowthRate"]
# The compiler has to refuse these files, so no library may hold them. scripts/check_refusals.py runs them.
REFUSED = {"Tests.RefusedTerms", "Tests.GuardProbe"}
# A folder shows at most twelve names. These are the exceptions.
WIDE = {"Growth1324/Lower", *(f"Growth1324/Lower/{x}" for x in ("ForestTable", "MaskedJoins", "RoundedParents", "TreeCoefficients"))}
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|axiom|unsafe|_unsafe_rec|extern|implemented_by|ofReduceBool|ofReduceNat|trustCompiler|"
                       r"skipKernelTC|(?:relaxedAutoImplicit|autoImplicit)\s+true)\b")
# The files outside the library that have the word `partial`. Those of the library stand in `commandModules` of Verify.lean.
PARTIAL = {"Tests.Support.Refuses", "Verify"}
# The only files that may read other files. The first two define the words of TABLES, and Verify.lean reads a list.
READERS = {"Growth1324.Upper.Table.Commands", "Growth1324.Lower.ForestTable.Reader", "Verify"}
READ = re.compile(r"\b(?:IO|FS|FilePath|readFile|readBinFile|include_str|include_bytes)\b")
# The stored tables. For each input of the lakefile: the file, the word that reads it, the reader file that defines this
# word and names the file, and the only module that uses it. The library of this module has to need the input.
TABLES = {
    "upperTable": ("data/upper-table.json", "given_table", "Growth1324.Upper.Table.Commands", "Growth1324.Upper.Table.Given"),
    "lowerTable": ("data/lower-table.txt", "table%", "Growth1324.Lower.ForestTable.Reader", "Growth1324.Lower.ForestTable.Data"),
}
DEFINES = re.compile(r"\b(?:elab|syntax|macro)\b")
# What scripts/check.sh builds in step 4, in this order.
BUILT = ["Growth1324", "Verify", "Tests", "Solution"]
# What `lake comparator` compares, and the only axioms that it allows.
COMPARED = {"challenge_module": "Challenge", "solution_module": "Solution", "theorem_names": ["Growth1324Comparison.growth_rate_1324"],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
# Claims in the outline of the paper that have no number. Tests/README.md needs a row for each.
OUTLINE = ["Section 1.2, the key inequality", "Section 1.2, the first fact", "Section 1.2, the second fact"]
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
MAP = ["Step", "File", "Declaration", "What it says"]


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


def file_of(name):
    return ROOT / (name.replace(".", "/") + ".lean")


def library_files():
    return {"Growth1324": ROOT / "Growth1324.lean", **lean_files("Growth1324")}


def not_built(targets, libraries, imports):
    """The modules that the targets do not build. Lake builds the modules of a target and everything that they import."""
    named = [g for t in targets for g in libraries[t].get("globs", [t])]
    todo = [m for m in imports if any(m.startswith(g[:-1]) if g.endswith(".+") else m == g for g in named)]
    built = set()
    while todo:
        m = todo.pop()
        if m in imports and m not in built:
            built.add(m)
            todo += imports[m]
    return sorted(set(imports) - built)


def default_targets(config):
    """`lake build` without a name has to build every module of the library, and Verify."""
    targets, libraries = config.get("defaultTargets", []), {lib["name"]: lib for lib in config["lean_lib"]}
    if unknown := [t for t in targets if t not in libraries]:
        return [f"the default targets {unknown} are no libraries"], 0
    files = {**library_files(), "Verify": ROOT / "Verify.lean"}
    imports = {m: [i for i, _ in Source(p).imports] for m, p in files.items()}
    bad = [f"the default targets do not build {m}" for m in not_built(targets, libraries, imports)]
    # A module that nothing imports has to be found, and without targets every module.
    if not_built(targets, libraries, {**imports, "Growth1324.Planted": []}) != sorted([*not_built(targets, libraries, imports), "Growth1324.Planted"]):
        bad.append("the check of the default targets does not find a module that nothing imports")
    if not_built([], libraries, imports) != sorted(imports):
        bad.append("the check of the default targets passes without a target")
    return bad, len(imports)


def inputs(config):
    """The inputs of the lakefile are the module list and the two tables. The library of the module that reads a table needs it."""
    paths = {"moduleList": "data/modules.tsv", **{name: row[0] for name, row in TABLES.items()}}
    bad = [] if {i["name"]: i["path"] for i in config.get("input_file", [])} == paths and "input_dir" not in config else ["lakefile.toml has other inputs"]
    needs = {i: [lib.get("globs", [lib["name"]]) for lib in config["lean_lib"] if i in lib.get("needs", [])] for i in paths}
    if needs != {"moduleList": [["Verify"]], **{name: [[row[3]]] for name, row in TABLES.items()}}:
        bad.append(f"lakefile.toml does not bind each input to the one module that reads it: {needs}")
    bad += [f"{path} is not there or is empty" for path in paths.values() if not (ROOT / path).is_file() or not (ROOT / path).stat().st_size]
    there = {str(p.relative_to(ROOT)) for f in ("data", "Growth1324") for p in (ROOT / f).rglob("*") if p.is_file() and p.suffix != ".lean"}
    return bad + [f"{path} is there, and no module may read it" for path in sorted(there - set(paths.values()))]


def settings():
    bad = []
    if (ROOT / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        bad.append(f"lean-toolchain is not {TOOLCHAIN}")
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    if "allowNonModules" in config:
        bad.append("lakefile.toml must omit allowNonModules")
    needed = config.get("require", [])
    if [(r.get("name"), r.get("rev")) for r in needed] != [("mathlib", MATHLIB)]:
        bad.append(f"lakefile.toml does not require Mathlib {MATHLIB} and nothing else")
    locked = {p["name"]: p["rev"] for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]}
    if locked.get("mathlib") != MATHLIB:
        bad.append("lake-manifest.json has another Mathlib revision")
    if config.get("leanOptions") != {"autoImplicit": False} or config.get("moreLeanArgs") != ["-DautoImplicit=false"]:
        bad.append("lakefile.toml does not switch autoImplicit off for the whole package")
    for lib in config["lean_lib"]:
        if set(lib) - {"name", "globs", "needs", "moreLeanArgs"}:
            bad.append(f"library {lib['name']} has a setting that this check does not know")
        if lib.get("moreLeanArgs", []) not in ([], ["-DElab.async=false"]):
            bad.append(f"library {lib['name']} has another compiler argument")
    bad += inputs(config)
    # Challenge.lean states the main theorem without a proof. It uses nothing of the library, and nothing uses it.
    challenge = Source(ROOT / "Challenge.lean")
    if any(not i.startswith("Mathlib.") for i, _ in challenge.imports) or len(re.findall(r"\bsorry\b", challenge.code)) != 1:
        bad.append("Challenge.lean has to import only Mathlib and to have exactly one open theorem")
    # Solution.lean proves the same statement with the main theorem of the library. `lake comparator` compares the two.
    solution = Source(ROOT / "Solution.lean")
    proof = "exact Growth1324.strong_growth_rate_1324"
    if [i for i, _ in solution.imports] != ["Growth1324.GrowthRate"] or solution.body.split() != challenge.body.replace("sorry", proof).split():
        bad.append("Solution.lean has to import only Growth1324.GrowthRate and to differ from Challenge.lean only in the proof")
    if json.loads((ROOT / "comparator.json").read_text(encoding="utf-8")) != COMPARED:
        bad.append("comparator.json compares something else")
    # `Growth1324` may build every module of the library. All other files are named by exactly one library.
    globs = [(lib["name"], g) for lib in config["lean_lib"] for g in lib.get("globs", [])]
    counts = {}
    for m in [*library_files(), *lean_files("Tests")]:
        hits = [name for name, g in globs if (m.startswith(g[:-1]) if g.endswith(".+") else m == g)]
        if len(hits) != (1 if m.startswith("Tests.") and m not in REFUSED else 0) and not (m.startswith("Growth1324.") and len(hits) == 1):
            bad.append(f"{m} is named by the libraries {hits}")
        for name in hits:
            counts[name] = counts.get(name, 0) + 1
    if empty := sorted({name for name, _ in globs} - set(counts)):
        bad.append(f"libraries without a file: {empty}")
    if unbuilt := sorted({name for name, g in globs if g.startswith("Tests.")} - set(BUILT)):
        bad.append(f"step 4 does not build the tests in {unbuilt}")
    builds = re.findall(r"(?m)^[^#\n]*\blake\s+build\b([^|\n]*)", (ROOT / "scripts" / "check.sh").read_text())
    if [b.split() for b in builds] != [["--wfail", *BUILT, "2>&1"]]:
        bad.append(f"scripts/check.sh does not build exactly {' '.join(BUILT)}, once and with --wfail")
    wrong, reached = default_targets(config)
    bad += wrong
    return bad, (f"toolchain, Mathlib revision and options agree, {len(counts)} libraries with special options or tests. "
                 f"The default targets build all {reached} modules of the library and Verify")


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
    bad, count, partial, defined, used = [], 0, set(), {}, {}
    for m, p in {**library_files(), **lean_files("Tests"), "Verify": ROOT / "Verify.lean", "Solution": ROOT / "Solution.lean"}.items():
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
            defined[m] = commands(whole, code)
        elif hit := READ.search(code):
            report(hit, f"{hit[0]}, but this file must not read other files")
        for name, (_, word, _, _) in TABLES.items():
            if re.search(rf"(?<![\w%]){re.escape(word)}(?!\w)", code):
                used.setdefault(name, set()).add(m)
    for name, (path, word, reader, module_) in TABLES.items():
        if defined.get(reader) != {word}:
            bad.append(f"{reader} defines the words {sorted(defined.get(reader, []))} and not only {word}")
        if used.get(name) != {module_}:
            bad.append(f"{word} is used in {sorted(used.get(name, []))} and not only in {module_}")
        # The path stands in the module or in the reader, once, and neither names another file.
        said = [x for m in (module_, reader) for x in re.findall(r'"([^"\s]*\.(?:txt|json|tsv|bin))"', file_of(m).read_text(encoding="utf-8"))]
        if said != [path]:
            bad.append(f"{module_} and {reader} name the files {said} and not only {path}")
    # Lean itself adds partial copies to recursive definitions. Verify.lean tests those. Here it is about the word.
    allowed = PARTIAL | {m for m, _ in verify_list("commandModules")}
    bad += [f"{m} has the word `partial` and is not listed for it" for m in sorted(partial - allowed)]
    bad += [f"{m} is listed for the word `partial` and does not have it" for m in sorted(allowed - partial)]
    return bad, (f"{count} files have no unproved step, no new axiom and no way around the kernel. "
                 f"{len(partial)} have a partial function. Only {len(TABLES)} modules read a stored table, one each")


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
            if i.split(".")[0] in ("Challenge", "Solution"):
                bad.append(f"{m} imports {i}")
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
        """The files are relative to Growth1324/."""
        m = "Growth1324." + place.replace("/", ".")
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
    paths = set(files.values()) | set(outside.values())
    for folder, dirs, names in ROOT.walk(on_error=lambda error: bad.append(str(error))):
        dirs[:] = [d for d in dirs if d not in {".git", ".lake"}]
        paths.update(folder / name for name in names if name.endswith(".lean"))
    for p in sorted(paths):
        if not p.read_bytes().startswith(b"module\n"):
            bad.append(f"{p.relative_to(ROOT)} must start with a module header")

    def reach(roots):
        found, todo = set(), list(roots)
        while todo:
            m = todo.pop()
            if m in own and m not in found:
                found.add(m)
                todo += own[m]
        return found

    begin = {m.rsplit(".", n)[0] for m in files for n in range(1, m.count(".") + 1)}
    bad += [f"{m} is listed in HEADS and there is no such file with a folder" for m in sorted(HEADS - (begin & set(files)))]
    for m, s in sorted(source.items()):
        _, kind, imports, condition = listed[m]
        bad += [f"{m} imports {i}, which is a test" for i, _ in s.imports if i.split(".")[0] in ("Tests", "Verify")]
        if kind not in ("statement", "overview", "proof", "codec", "table", "facts") or (kind == "overview") != (m in OVERVIEWS):
            bad.append(f"{m}: {kind} is not its kind")
        if imports != ("module" if s.keyword else "plain"):
            bad.append(f"{m}: the list says {imports}")
        if m in OVERVIEWS and s.body:
            bad.append(f"{m} is an overview and declares something")
        if m not in OVERVIEWS | HEADS and m in begin:
            bad.append(f"the name {m} begins the name of another module")
        part = m.split(".")[1:2]
        if part and part[0] in ("Upper", "Lower", "Forest"):
            others = {"Upper": {"Lower"}, "Lower": {"Upper"}, "Forest": {"Upper", "Lower"}}[part[0]]
            bad += [f"{m} imports {i} from another part" for i in own[m] if i.split(".")[1:2] and i.split(".")[1] in others]
    bad += [f"Statement imports {i}" for i, _ in source["Growth1324.Statement"].imports if not i.startswith("Mathlib.")]
    if sorted(verify_list("overviews")) != sorted((m, "true" if source[m].keyword else "false") for m in OVERVIEWS):
        bad.append("Verify.lean does not list the four overviews with the form of their import lines")
    wrong, results = paper_map(source)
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
        where = str(folder.relative_to(ROOT))
        if (len(names) > 12) != (where in WIDE) and folder != ROOT:
            bad.append(f"{where} shows {len(names)} names" + (", so it needs no entry in WIDE" if where in WIDE else ""))
    return bad, (f"{len(files)} modules, all listed and all imported by Growth1324. "
                 f"Checked {len(paths)} module headers. docs/paper-map.md has {results} rows")


def numbers(words):
    """The numbers in a text such as `(2) and (3) in Proposition 8, (20) to (25)`."""
    found = []
    for first, last in re.findall(r"\((\d+)\)(?: to \((\d+)\))?", words):
        found += range(int(first), int(last or first) + 1)
    return found


def printed():
    """What is wrong with the table of printed statements in Tests/README.md.

    Each numbered theorem, proposition, lemma and corollary of the paper and each claim in OUTLINE needs a row with its
    theorem in Lean. Each numbered formula needs a row too, or it stands in one of the two lists below the table."""
    paper = (ROOT / "paper" / "growth-1324.tex").read_text(encoding="utf-8")
    kinds = re.findall(r"\\begin\{(theorem|proposition|lemma|corollary|definition|example)\}", paper)
    needed = [f"{kind.capitalize()} {n}" for n, kind in enumerate(kinds, 1) if kind not in ("definition", "example")] + OUTLINE
    text = (ROOT / "Tests" / "README.md").read_text(encoding="utf-8")
    bad, titles = [], []
    for line in text[text.find("| Paper | File | Theorem |"):].split("\n\n")[0].split("\n")[2:]:
        title, file, names = [*(cell.strip() for cell in line.strip().removeprefix("|").split("|")), "", ""][:3]
        titles.append(title)
        link, theorems = re.fullmatch(r"\[`[\w/]+`\]\(([\w./]+\.lean)\)", file), re.fullmatch(r"`[\w']+`(?:, `[\w']+`)*", names)
        if not (link and theorems):
            bad.append(f"Tests/README.md, {title}: this row has no file or no theorem")
        elif not (place := ROOT / "Tests" / link[1]).is_file():
            bad.append(f"Tests/README.md, {title}: there is no file {link[1]}")
        else:
            there = {name.split(".")[-1] for name in re.findall(r"(?m)^theorem ([\w.']+)", place.read_text(encoding="utf-8"))}
            bad += [f"Tests/README.md, {title}: {link[1]} has no theorem {name}" for name in names.replace("`", "").split(", ") if name not in there]
    formulas = len(re.findall(r"\\label\{eq:", paper))
    lists = [m[1] for m in re.finditer(r"(?m)^- (?:Part of a statement|Definitions and conditions): (.*)$", text)]
    said = sorted(n for words in [*(t for t in titles if t.startswith("Formula ")), *lists] for n in numbers(words))
    if len(lists) != 2 or said != [*range(1, formulas + 1)]:
        bad.append(f"Tests/README.md accounts for the formulas {said}, and the paper has {formulas}")
    bad += [f"Tests/README.md has {titles.count(m)} rows for {m} of the paper" for m in needed if titles.count(m) != 1]
    bad += [f"Tests/README.md, {t}: the paper has no such statement" for t in titles if t not in needed and not re.fullmatch(r"Formula \(\d+\)", t)]
    return bad + ["the paper has no numbered result"] * (not kinds), len(titles)


def finished():
    """A finished paper does not even define the command for an open place. The other files mark one with two square brackets."""
    marks = {"paper/*.tex": r"\\pending", "README.md": r"\[\[(?!require\]\])", "CITATION.cff": r"\[\[", "docs/*.md": r"\[\[", "Tests/*.md": r"\[\["}
    bad, count = [], 0
    for pattern, mark in marks.items():
        paths = sorted(ROOT.glob(pattern))
        bad += [f"there is no file {pattern}"] * (not paths)
        for path in paths:
            count += 1
            lines = path.read_text(encoding="utf-8").split("\n")
            bad += [f"{path.relative_to(ROOT)}, line {n}: {line.strip()[:120]}" for n, line in enumerate(lines, 1) if re.search(mark, line)]
    wrong, rows = printed()
    return bad + wrong, f"{count} files have no open place, and {rows} printed statements have their theorem in Lean"


def main():
    checks = {"settings": settings, "text": text, "modules": modules, "finished": finished}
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
