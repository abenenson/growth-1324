# How the library is checked

## What a check needs

| Step of `scripts/check.sh` | What it needs |
| --- | --- |
| 1. Settings, 2. Text, 3. Modules | Bash and Python |
| 4. Tables | Python. It writes the missing byte files with [`scripts/generate`](data-format.md#write-the-generated-files) |
| 5. Build, 6. Refusals, 7. Replay | Lean, and the compiled files of Mathlib |

- **System:** Linux on a little-endian machine with Bash, the usual commands such as `dirname` and `sed`, Git, Python 3.12 or later as `python3`, and a `ps` that knows the columns `pgid` and `rss`.
- **Lean:** the version in [`lean-toolchain`](../lean-toolchain), with Lake and `leanchecker`, which come with it. `lake exe cache get` downloads the compiled files of Mathlib.
- **Git:** if Git on your machine rewrites GitHub addresses, run `export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1` in the same shell first. The command `git config --get-regexp insteadof` shows such a rule. With one, Lake writes the stored address of each package again at every call and prints a message. `scripts/replay` takes this extra output for a failure, and calls side by side can stop with `could not lock config file`. Such a stop says nothing about the proof.
- **Clone:** for a full check from the beginning take a separate clean clone of the commit, with an empty `.lake/build` and no list in `replay/`. Save the logs outside the clone.
- **Disk:** step 4 writes 2,234 files with 2,032,096,424 bytes, without the overhead of the file system. The clone, Lean, Mathlib, the compiled files and the logs need more space. After the first full check the build output for the library, `Verify` and the tests occupied about 10.4 GB, including build records. The largest use of the disk during a check was not measured.
- **Memory:** the test `Tests/Upper/Keys/Partition` needs about 7 GiB by itself, so 8 GB of memory are hardly enough for a full check. In our run each module of the library was built and replayed with a limit of 4 GiB, except one, `Growth1324/Lower/Data/Facts/Slope/Part686`, which had 8 GiB. `scripts/check.sh` does not limit how many modules Lake builds at a time. The build sets a limit of its own for [two modules](organization.md#libraries-in-the-lakefile) only.
- **Time:** step 7 checks 4,801 modules, one after the other unless `scripts/replay --jobs N` has run before. In our run the recorded seconds for the replays added up to about 32 hours, measured with up to ten at a time. With one process step 7 can therefore take more than a day.

Our run had up to ten modules at a time. The times are those of our scheduler. The commands on this page have not been run as a whole on this version.

| Part of the run | Time | Limit of memory for one module |
| --- | --- | --- |
| Build of the library | 3 h 7 min | 4 GiB, for one module 8 GiB |
| `leanchecker` for the library | 3 h 24 min | 4 GiB, for one module 8 GiB |
| `Verify`, the tests and the refusals | about 5 minutes | at most 8 GiB |

To compile only `Statement.lean`, which has all definitions of the theorem, run

```sh
lake exe cache get
lake build --wfail Growth1324.Statement
```

This needs no script and no table. To check the theorem without `scripts/check.sh`, run

```sh
export LAKE_ARTIFACT_CACHE=false
python3 -I -B scripts/generate
lake exe cache get
lake build --wfail Growth1324 Verify
```

Python only writes the byte files here, and [it need not be trusted](data-format.md#write-the-generated-files). The library and `Verify` read 2,154 of the 2,234 files that it writes. The other 80 are the table `label`, which only a test reads. All other byte files and lists that the two read are in Git.

Begin with an empty `.lake/build`. The first line switches the artifact cache of Lake off. A line with the words `PANIC at` is a failure, also if Lake ends with status 0. Step 5 below gives the reasons. These commands leave out the tests, the refusals and the replay.

## `scripts/check.sh`

It stops at the first failure. Steps 1 to 3 need Python 3.12 or later and no Lean. `--quick` runs only these three, and its last line says so. They read the files as text and compile nothing. So they do not find every `sorry`, for example none inside an interpolated string. The build in step 5 and `Verify.lean` decide whether every proof is complete.

The full check also runs the tests. Use a separate clean clone with an empty build folder, and change nothing in it during the run. With `--jobs 4`, `scripts/replay` checks four modules at a time.

```sh
export LAKE_ARTIFACT_CACHE=false
lake exe cache get
python3 -I -B scripts/generate
lake build --wfail Growth1324 Verify Tests SerialTests LargeTests LabelTests CloseTests
python3 -I -B scripts/replay --jobs 4
bash scripts/check.sh
```

The full check is about one commit, so it needs a Git clone. At the start and at the end no file may differ from the commit, and `HEAD` has to be the same. The last line names the commit. `--quick` does not look at this.

A script passes only if it ends with status 0 and its last line starts with the words that `check.sh` expects, for example `PASS modules:`. So a script that was emptied or cut does not pass. This does not protect against a changed script. Compare the files with the commit for that.

1. **Settings.** The toolchain and the Mathlib revision are the pinned ones. `autoImplicit` is off for the whole package. No library passes the compiler any other option than the ones in [organization.md](organization.md#libraries-in-the-lakefile). The step would also let `-M 3500` pass, a memory limit that no library has. Each test belongs to exactly one library, except the six files that Lean has to refuse. Step 5 names exactly the library, `Verify` and all these libraries of tests. Some tests of the upper bound also test `autoImplicit` while they compile.
2. **Text.** The step looks for certain words outside comments and strings. It refuses `sorry`, `admit`, `native_decide`, `axiom`, the known ways around the kernel, and an option that switches `autoImplicit` on. The checks of the proofs and of what they depend on need the full run. The word `partial` stands only in the files that are listed for it, and `unsafe` in none. Only three files of the library and `Verify.lean` may read other files. For the other files the step only searches for a list of words with which Lean code reads a file. The three files define commands for reading, and each byte file that a command names has to be in the manifest.
3. **Modules.** The files are exactly those of [`data/modules.tsv`](../data/modules.tsv). `import Growth1324` reaches all of them. The [rules for files](organization.md#rules) hold as far as that page says, and the four overviews declare nothing. Each file has the form that the list records, with the module system or without. In all files, tests included, the import lines have a form that Lean 4.36 accepts, and no `import` follows after them. Each imported file of this repository exists, no file with the module system imports one without it, and only files with the module system write `public`, `meta` or `all`. Each file that [paper-map.md](paper-map.md) names exists, and each declaration there is declared in a file of its row. A name in the last column has to be declared in some file of the table. The step cannot tell which files are new. It does not look for a `public` that is missing, for a file that is missing in Mathlib or for a circle of imports. Lean finds the last two in step 5.
4. **Tables.** `scripts/generate` writes the generated byte files. Then the files in `raw/` and `data/` are compared with [`data/MANIFEST.tsv`](../data/MANIFEST.tsv) both ways, first the names and then the sizes and hashes.
5. **Build.** The library, `Verify` and the tests, with warnings as errors. `Verify.lean` has to report its declarations, and their modules have to be as many as `data/modules.tsv` lists. Lake keeps a compiled file whose source and options have not changed. So every module is built from the sources of this commit only if `.lake/build` was empty before. Lake ends with status 0 although Lean has panicked, so a line with the words `PANIC at` is a failure here. The script switches the artifact cache of Lake off (`LAKE_ARTIFACT_CACHE=false`), but it does not empty this folder.
6. **Refusals.** `scripts/check_refusals.py` compiles the six files with the items that have to fail: 30 wrong inputs and two tests of a setting. Each item must give exactly one error, with the marked message fragments in order. Whether that error has the intended cause is for a reader to judge. Another error or any warning is a failure. The script knows the names of all items. Lean has to end with status 1, write nothing to the standard error, report errors in this file only and not panic. The two tests of a setting, G1 and K10, use a name that was never declared, which Lean refuses because the script switches `autoImplicit` off. The last line gives both numbers.
7. **Replay.** `scripts/replay` checks every compiled module of the library again, as described next.

## `scripts/replay`

It starts one checker process for each module of `data/modules.tsv` except the four overviews, in the order of the imports, and stops at the first failure.

```sh
python3 -I -B scripts/replay --list      # only print the plan
python3 -I -B scripts/replay --jobs 4    # four processes at a time
```

The first command needs only the source files. The second one needs the built library and starts a new list.

**What it proves.** The checker is `leanchecker`, which comes with Lean. It loads the compiled imports of a module and gives the declarations of the module to the kernel once more. So a compiled file cannot hold a theorem that the kernel refuses, whatever the compiler or a command did when it wrote the file.

**The call for one module.** The checking itself is one call of `leanchecker` for each module. The script adds the limits, the comparisons and the list that are described below. You can make the same call yourself, for example for the module with the main theorem:

```sh
LEAN_NUM_THREADS=1 LAKE_ARTIFACT_CACHE=false lake env leanchecker -v Growth1324.GrowthRate
```

It has passed if the exit status is 0 and the only line is `replaying Growth1324.GrowthRate`.

**What it does not prove.**

- It does not compare the compiled files with the sources. That they come from the sources of this commit rests on step 5, with an empty `.lake/build` before and without the artifact cache.
- It does not check the four overviews. Step 3 tests that their sources have only imports, and `Verify.lean` that their compiled files declare nothing.
- It takes the imports as they are. Only the own call of a module finds a false theorem in it, not the call of a module that imports it. This is why there is one call for each module of this library. Mathlib and the libraries of Lean are not checked again.
- It uses the kernel of the same Lean version. It is no second, independent checker.
- It accepts every axiom, and it does not look at the statement. `Verify.lean` checks both.
- It passes over unsafe and partial declarations. The kernel refuses a theorem that uses an unsafe one.

**Names.** `leanchecker X` checks every module whose name begins with `X`. This is why the file that joins a table is `X.Table`, beside the parts, and why no module with declarations has a name that begins another module's name. The names come from the module list, never from a pattern.

Four modules have a name that begins others: `Growth1324` and the overviews `Shared`, `Upper` and `Lower`. They are left out. Before that, the script runs the module check of step 3 itself, which shows that their files declare nothing.

**Before it starts.** The module check has to pass, so the list names exactly the files of the library. Every module needs its compiled files, the overviews too. A file with the module system has three, and its proofs are only in the last one, so a missing part is refused too. No old compiled file may stand below the name of a module, because the checker would read it in the same process.

**What counts as passed.** The process has to end with status 0 and write exactly the line `replaying` with the name of this module, and nothing else. A warning is a failure. By default a process may run for 15 minutes and use 8 GiB. In our run each check took less than 4 minutes, with a limit of 4 GiB, and 8 GiB for one module. `--seconds` and `--memory` change the limits, for example for a slower machine. The script looks at both every half second, so a process that ends before the next look can pass a smaller limit.

**The list.** `replay/COMMIT.tsv`, with the full hash of the commit, names each module that has passed, with the hashes of its compiled files. It also names the four overviews as "not replayed, declares nothing", with the hashes of theirs. It belongs to this commit in this folder. `--record` gives it another name. For a trial take a name in the same folder, for example `--record replay/trial.tsv`, because Git ignores `replay/`. `scripts/check.sh` goes on only with `replay/COMMIT.tsv`. If the list is there already, the script does not start. This holds for an empty file too. A new list names every other list of the same commit in `replay/`, with its hash.

**Failures stay in the list.** Each module that fails gets a line with the time, the module and the reason. A stop gets one line too. It names the signal and no module. If the checks of a run are withdrawn, the list gets one line for each reason, and the first one has the number of modules. A failure is written as soon as it is known, and no later run takes the line away. The last line of each run in the list says how the run ended and how many such lines the list has up to there. The script also prints this number at the end, with the number of other lists.

**When a run may go on.** `--continue` goes on with a list in three cases:

- a module came to the limit of time or memory of this script,
- the run was stopped with Ctrl-C, SIGTERM or SIGHUP,
- every module has passed already, and the list names all of them.

In the first two cases the checker must have written nothing at all, or only its line `replaying` with the name of the module, and the comparison at the end of the run must have found no change.

After anything else the script refuses the list for good, for example after a module that the checker refuses, or after a commit during the run. Every run in the list has to say how it ended. So the script also refuses a list after SIGKILL, or after a comparison at the end that broke off. It refuses an empty file, a list that ends in the middle of a line, a line of an unknown kind, and a line of a module in which a column is missing. It does not check what only informs, such as the time and the memory of a module, the words of a reason, and the hash of another list. Then keep the list in `replay/` under another name and begin a new one.

With `--continue`, every line has to fit the compiled files as they are now, those of the modules below, and the versions of Lean and Mathlib. If one line does not fit, the list is refused for good too, and the script prints the same two numbers as at the end of a run. `scripts/check.sh` uses `--continue`, so `scripts/replay --jobs 4` can run first. The last line says how many modules had passed before.

**After a time limit.** If the list may go on, leave the compiled files as they are, give the module more time, and start the full check again:

```sh
python3 -I -B scripts/replay --continue --seconds 1800
bash scripts/check.sh
```

**What to look at in the end.** The exit status, the last line, the commit that it names, and how many modules had passed before. If the list comes from another program, look at the evidence of that program too.

**Nobody may build or commit during a run.** Use a clone in which nothing else happens. Each time a module has passed, the script looks at the size and the time of all compiled files and at the hashes of this module's own files, before it writes the line. At the end of every run, also after a failure, a limit or a stop, it compares the folder with the commit, and the hashes of all compiled files with those of the start. It leaves out the second comparison if it has already found a change. It says on the screen that it compares, and until this is done, Ctrl-C, SIGTERM and SIGHUP have no effect. If it finds a change, the run fails and takes away the lines of all modules that it has checked. It can miss a change that is undone before the script looks again.

**A list from another program.** Another program may start the same checker for each module and write its results as such a list. The list then has to name this program in a line that begins with `# written by`, and all modules have to be in it. The last lines of `scripts/replay` and `scripts/check.sh` name the program too. `scripts/replay` compares the hashes in the list with the compiled files. It cannot tell whether the other program has checked them.

**Count.** At the end, the modules that have passed and these four must be exactly the modules of the library, by name and by number.

**Controls with a stand-in.** In earlier tests of the scripts without Lean, the module checks refused three faults before reaching the stand-in for the checker. The stand-in reported the fourth as an error.

- an import of a module that does not exist,
- a module omitted from `data/modules.tsv`,
- a declaration planted in an overview,
- a damaged compiled file.

It also refuses a checker that fails, crashes, writes nothing, warns, names another module, takes too long or needs too much memory. In the trials a compiled file was exchanged during a run and put back afterwards. The script found this, the run failed, and its list was refused for good. The same happened with a commit and with a new file, also when the run was stopped before the change was undone. The script does not start with a file that differs from the commit or with a list that is there already.

With `--continue` it refuses a list of another commit, of another folder, with a line that does not fit, with a missing line about a failure or about the end of any run, or with one that does not have its form, and after a module that the checker has refused. A module that came to a limit and then passes leaves its line in the list, and the last line counts it. If a refusal and a stop come at the same moment, both are in the list.

## `Verify.lean`

It writes the statement out with the definitions of `a` and `Avoids`, proves it by `growth_rate_1324` without an argument, and fixes the list of axioms. It also compares the modules that Lean has loaded with `data/modules.tsv`, both ways.

One check starts from every declaration of the library that is neither unsafe nor partial, also from those that the main theorem does not use. It reads all types, values and proofs again, down into Mathlib and Lean, and allows only `propext`, `Classical.choice` and `Quot.sound`. If it finds anything else, it prints the names that lead there.

**Unsafe and partial declarations.** The kernel refuses every safe declaration that uses one, so the walk does not start from them. If it still meets one, the check fails. Three modules define commands or read stored text and may have such declarations. The check prints the name and the kind of each. In the other modules it allows only copies that Lean's compiler adds. There are two kinds:

- `f._unsafe_rec`, a partial copy of a recursive definition `f`,
- `T.ctorIdx._impl`, an unsafe copy of the function that numbers the constructors of a type `T`.

For such a copy the check compares the name, the kind, the module, the universe parameters and the type with those of its safe original. For a constructor number it also limits the constants that the body may use. It does not test whether the bodies are equal. The check prints how many copies there are and in which modules. Everything else that is unsafe or partial is an error.

For the main theorem the check also lists the opaque constants that it reaches. A function that was written with `partial` and calls itself is one of them, and the check refuses it, also if it belongs to Lean or Mathlib.

**The four overviews.** The last check reads all parts of their compiled files, and none may have a declaration.

**Planted faults.** Before each of these checks looks at the library, it has to report faults that were made for this purpose, such as a proof by `sorryAx`, a use of an unsafe declaration, a missing declaration, a copy without its original and a declaration in an overview.

The main theorem is proved from a conditional one, `growth_rate_1324_of_bounds`, which has the two bounds as hypotheses. `Verify.lean` checks the type and the axioms of this one too.

## Record of our own checks

### Checks for version 1.1.0

The library under `Growth1324/`, its root module, `Verify.lean`, the toolchain and the dependency manifest are unchanged from v1.0.0. The new files under `Tests/Paper/` are consumers of the library. The [table of the tests](../Tests/README.md#statements-from-the-paper) lists the statements they check.

We made no full build of this commit on our own machine. We built `Verify` and all tests with `lake build --wfail` against the compiled library, in an output folder that held no compiled tests at the start. Four files in `Tests/Paper/` were added after this build, first `VertexCharges`, `AllowedInterleavings` and `RoundingLaw`, then `ReaderInterleavings`. We built them in the same folder and ran the build of all targets again after each of the two steps. The sources of the other tests and the hashes of their compiled files stayed the same. Before the first build and after the last one we compared the hashes of all compiled library files that Lean loads with those of the second build below. They were the same. `leanchecker` checked every module under `Tests/Paper/`, with [one call for each module](#scriptsreplay).

We ran steps 1–3 with `bash scripts/check.sh --quick`, and we compared the generated files with the manifest as in step 4. We did not repeat the six file refusals of step 6 or the replay of the library in step 7.

The [workflow on GitHub](../.github/workflows/lean.yml) checks each pushed commit from the beginning, with the official compiled Mathlib and without compiled files from an earlier run. It builds the library, `Verify` and all tests, compares the refusals, and replays the library with `leanchecker`. It does not replay the tests. It divides the work into many jobs, so it does not run the commands on this page in their order. GitHub shows the result beside the commit.

### Earlier checks of the library

Two complete builds started from empty folders with the official compiled Mathlib. The first included the checks in the table below. The second used revised memory limits and comments in `lakefile.toml`. Its compiled library files were identical byte for byte to those of the first build. The build records, such as traces and linker arguments, differed.

The theorem `growth_rate_ends` was added after both builds. It gives [both ends](paper-map.md#the-number-11999) of the interval in the paper. The table below describes the tests before the addition of `Tests/Paper/`.

An attempt between the two builds stopped in one module at a memory limit that the settings then gave to Lean. The kernel gave no verdict on the proof at that place, and it had rejected no proof. This version no longer sets that limit.

| Check | Ran on |
| --- | --- |
| Generated files, 2,234, compared with `data/MANIFEST.tsv` | both builds, with the same files |
| Build of the library, with warnings as errors | both builds, with the same compiled files |
| Kernel check with `leanchecker`, 4,801 modules | the first build |
| `Verify` | the first build |
| Tests | the first build, without the theorem `growth_rate_ends` |
| Refusals | the first build |
| `scripts/check.sh`, all seven steps, with the results from before | the first build |

Both builds used our own scheduler, with one call of `lake build` for each module. For the kernel check it started one call of `leanchecker` for each module with declarations, and wrote the list of the replay itself. The [commands on this page](#scriptschecksh) start the same two programs. There Lake chooses the order of the modules, and `scripts/replay` starts the checker and writes the list. On this page, "our run" means the first of the two builds with its checks.

Lean's own kernel is the only checker that has checked this proof. The replay uses the same kernel, so it is no second, independent checker.

The files of this version are fixed by the Git ids below. Git computes an id from the contents alone, so a clone with the same ids has the same files. One command prints them:

```sh
git ls-tree HEAD .gitignore Growth1324 Growth1324.lean Tests Verify.lean data lake-manifest.json lakefile.toml lean-toolchain raw scripts
```

```text
100644 blob e95d0d44a37c4b230082157bb15de49c404d7098	.gitignore
100644 blob c587ef30c0fe25567711b30f9610790db683504a	Growth1324.lean
040000 tree c1c2019be1c8bf54093602a09405f58c0bbebd86	Growth1324
040000 tree 03628c581dbdf9d2e6a116183e923d4758691aa5	Tests
100644 blob c8e97eb0e20a201b5a34cff987b3063b8f87313d	Verify.lean
040000 tree 660ba7e8dddb4602acf2c6c61cdb4e47ad6e1d26	data
100644 blob e13c3e2aab78c408c92dd9937b5c434c1aa1bb3d	lake-manifest.json
100644 blob b4fa2aa39500b032de015d8090daa15cfbb1e8a4	lakefile.toml
100644 blob 00f848359b1cdaf7c12cd6b7acc5b4364752e154	lean-toolchain
040000 tree b1b2a95b601749ca80a276c3abb29fcbca410d9c	raw
040000 tree d800c2b8f588fe5f43579b30fd22dde49a58c368	scripts
```

The byte files that a script writes are not in Git. [`data/MANIFEST.tsv`](../data/MANIFEST.tsv) has their hashes, and step 4 compares them.
