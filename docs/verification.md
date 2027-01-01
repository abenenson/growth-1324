# Checking the full library

After [building the library](../README.md#check-it), export it from the repository root with Lean 4.36.0.

```sh
lake env leanexport Growth1324 Verify > library.jsonl
```

`library.jsonl` · 2,764,189,678 bytes · SHA-256 `451ddc87fc51ac221558888e184d55ab6b731cae55733eb904435348da470ff7`

While Lean compiles the library, short programs written in Lean read two small tables of this repository, `data/upper-table.json` and `data/lower-table.txt`, and work out further numbers from them. The checkers below do not run these programs. They read only the finished proofs in the export.

Install Lean 4.37.1 separately so the project stays on Lean 4.36.0.

```sh
elan toolchain install leanprover/lean4:v4.37.1
```

Save this configuration as `kernel.json` beside the export.

```json
{
  "use_stdin": false,
  "export_file_path": "library.jsonl",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "num_threads": 4,
  "nat_extension": true,
  "string_extension": true
}
```

We ran the six executables from the Lean 4.37.1 `bin` directory one at a time, each in its own bubblewrap sandbox. The commands below use paths relative to the export directory.

```sh
leanchecker-paranoid --silent --from-export library.jsonl
lean4lean --import library.jsonl
nanoda_bin kernel.json
con-leche --jobs=4 library.jsonl
con-ron --jobs=4 library.jsonl
leanchecker --silent --from-export library.jsonl
```

By default these two start one worker for each hardware thread, up to 16 for con-ron. With 32 threads this took more than 16 GiB of memory, so we set the number.

We used x86-64 Linux with 16 cores and 32 hardware threads. Each job checked the SHA-256 digest before running the checker. The elapsed time and peak memory include that step. Memory is rounded down to whole MiB.

| Checker | Seconds | Peak memory (MiB) | Result |
| --- | ---: | ---: | --- |
| `leanchecker-paranoid` | 1021 | 7039 | accepted |
| `lean4lean` | 1195 | 5848 | accepted |
| `nanoda_bin` | 154 | 11109 | accepted |
| `con-leche` | 144 | 10176 | accepted |
| `con-ron` | 119 | 8108 | accepted |
| `leanchecker` | 926 | 6152 | accepted |

nanoda reports `Skipped exported but unpermitted axioms ["sorryAx"]` because the export includes Lean’s own declaration of `sorryAx`, which no declaration in this library uses.

`elan run leanprover/lean4:v4.37.1 lake check --paranoid --from-export library.jsonl` runs the same six checkers in one command. On a machine with many hardware threads it can need more than 16 GiB of memory, because con-leche and con-ron start one worker for each thread, con-ron at most 16. Both this command and `lake comparator` require Linux with bubblewrap and user namespaces enabled.

The export file alone does not establish which commit produced it. To check a particular commit, build it and make your own export.

## Compare Challenge and Solution

The six checkers of Lean 4.36.0 did not finish this comparison within 90 minutes on four processors in our run, so we use those of Lean 4.37.1.

Run these commands from the repository root with [`comparator.json`](../comparator.json) in place. You need Linux with bubblewrap and user namespaces enabled, elan with both toolchains installed, the project's Lean 4.36.0 dependencies and space to write both exports in the parent directory. Lean 4.36.0 exports the statement and the solution. The last command compares them with Lean 4.37.1.

```sh
lake build Challenge Solution
mkdir -p ../export-for-comparison
lake env leanexport Challenge -- Quot Quot.mk Quot.lift Quot.ind Growth1324Comparison.growth_rate_1324 propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam > ../export-for-comparison/challenge.jsonl
lake env leanexport Solution -- Quot Quot.mk Quot.lift Quot.ind Growth1324Comparison.growth_rate_1324 propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam > ../export-for-comparison/solution.jsonl
elan run leanprover/lean4:v4.37.1 lake comparator --paranoid --challenge-from-export ../export-for-comparison/challenge.jsonl --solution-from-export ../export-for-comparison/solution.jsonl
```

All six checkers accepted the solution. The block took 2,304 s on four processors, including 2,168 s for the comparison. Peak memory was 11,375,292,416 bytes (10.6 GiB). We used a checkout that had already been built, two Lean threads, a 16 GiB memory limit, no swap and a sandbox wrapper for bubblewrap.

## `scripts/check.sh`

The script checks one commit in a Git clone and stops at the first failure. At the start and at the end no file may differ from the commit. For a check from the beginning, `.lake/build` has to be empty. The [workflow on GitHub](../.github/workflows/lean.yml) runs the same script. It needs Linux, Git, Bash and Python 3.12 or later.

1. **Settings.** The Lean version, the Mathlib revision, the compiler options and the inputs of the lakefile. The default targets reach every module.
2. **Text.** No `sorry`, `admit`, `native_decide`, `axiom` or known way around the kernel outside comments and strings and outside `Challenge.lean`, which only states the theorem for the comparison. Each table is read by one module only. The paper and the guides have no open place, and [`Tests/README.md`](../Tests/README.md#statements-from-the-paper) gives a theorem for each numbered result and each numbered formula of the paper that makes a claim.
3. **Modules.** The files are those of [`data/modules.tsv`](../data/modules.tsv) and follow the [rules for files](organization.md#rules). [`paper-map.md`](paper-map.md) names only files and declarations that exist.
4. **Build.** `lake build --wfail Growth1324 Verify Tests Solution` with two threads. Warnings are errors. A line with the words `PANIC at` is a failure too, because Lake then still ends with status 0.
5. **Refusals.** Two test files have nine wrong items. Each has to give its own error and no other.
6. **Replay.** The kernel checks the declarations of the 316 modules that declare something once more, with the function `replayFromImports` of Lean's own program `leanchecker`. [`ReplayOne.lean`](../scripts/ReplayOne.lean) runs it for each module in a process of its own, because in Lean 4.36.0 `leanchecker` crashes if one process checks several modules. The other four modules only import and declare nothing, which step 4 tests.

`bash scripts/check.sh --quick` runs only steps 1 to 3, without Lean.

[`Verify.lean`](../Verify.lean) is part of step 4. It writes out both final theorems, with the limit down to the permutations and the clauses on the series with the numbers `a n` of `Statement.lean`, and proves them without a hypothesis. From every safe declaration of the library it follows all types, values and proofs down into Mathlib and Lean, and it allows only `propext`, `Classical.choice` and `Quot.sound`. It names each function written with `partial`. Only the reader of the lower table has such functions, and no theorem can use them. Before each check, planted faults have to be found.
