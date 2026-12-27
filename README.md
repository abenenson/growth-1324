# The growth rate of 1324-avoiding permutations lies between 11 and 12

[![Lean CI](https://github.com/abenenson/growth-1324/actions/workflows/lean.yml/badge.svg)](https://github.com/abenenson/growth-1324/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/growth-1324)](https://github.com/abenenson/growth-1324/releases/latest)

**The growth rate of the permutations that avoid 1324 exists, and it is greater than 11 and less than 12.**

[Paper (PDF)](paper/growth-1324.pdf) · [TeX source](paper/growth-1324.tex) · [How the library is checked](docs/verification.md) · [Citation](CITATION.cff) · [Apache 2.0](LICENSE)

The current paper is in [paper/](paper/) and on [Zenodo](https://doi.org/10.5281/zenodo.25663351). The PDF attached to release v1.0.0 is the earlier version. The [software archive](https://doi.org/10.5281/zenodo.25680426) has a separate DOI.

This is the Lean 4 proof that belongs to the paper of the same title by Adam Benenson. In these files "the paper" always means that one.

The library and its tables were built from an empty folder on the official compiled Mathlib, and then the kernel checked again every module that declares anything. Since then only memory limits and comments of `lakefile.toml` have changed in the library. The library of this version was then built from an empty folder as well, and its compiled files are the same byte for byte. The tests ran on the first build. One theorem was added to `Tests/Statement.lean` later, and this file was compiled by itself. [How the library is checked](docs/verification.md) says what ran on which build and gives the Git ids of the files.

## What is proved

A permutation contains **1324** if it has four entries, read from left to right, that are ordered by size like 1, 3, 2, 4. They need not be adjacent. For example, **2 4 1 3 5** contains the pattern, because of the entries 2, 4, 3 and 5.

Let $a_n$ be the number of permutations of length $n$ that avoid this pattern. From $n=0$ on these numbers are $1,1,2,6,23,103,\ldots$

**Main theorem.** The limit $L=\lim_{n\to\infty}a_n^{1/n}$ exists, and

$$11 \lt L \lt 12.$$

The series $\sum_{n\ge 0} a_n t^n$ converges for $0\lt t\lt 1/L$ and diverges for $t\gt 1/L$.

## Earlier work

The strongest journal bounds known to us are $10.271012\le L\le 13.5$, due to Bevan, Brignall, Elvey Price and Pantone. Among the public reports from December 2026, Magnus states $10.758\le L\le 12.489962$, with a proof in Lean that builds on work of Gu, Du and Tiruviluamala, among others. Before that report the best stated bounds were $L\ge 10.7545$, with an exact certificate by Tiruviluamala, and $L\le 12.863200499$ by Kleiner and Mansour, and Du had proved $L\ge 10.753$ in Lean. We improve the bounds on both sides.

Bevan, Brignall, Elvey Price and Pantone also showed how to cut a permutation that avoids 1324 into a staircase of pieces, and Gu described the pieces by plane forests and gave the crossing rule in this form. The paper has the references.

## Read the statement

[`Statement.lean`](Growth1324/Statement.lean) has every definition that the theorem uses, and it imports only Mathlib. It also proves that its definition of avoiding 1324 is the usual one (`avoids_iff_not_contains`) and that the first six numbers are those above (`first_counts`).

`GrowthRate1324` is the proposition. The theorem `Growth1324.growth_rate_1324` takes no arguments. In a plain Lean file use `import Growth1324` for the [whole library](Growth1324.lean), or `import Growth1324.Statement` for the definitions and the statement alone.

```lean
import Growth1324

example : Growth1324.GrowthRate1324 := Growth1324.growth_rate_1324
#print axioms Growth1324.growth_rate_1324
```

[`Verify.lean`](Verify.lean) writes the statement out in full, applies the theorem without arguments, and allows only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Follow the proof

Both bounds cut a permutation into pieces that are described by plane forests. How two neighbouring pieces interleave decides whether they form a 1324.

1. [`Shared.lean`](Growth1324/Shared.lean) lists what both bounds use. [`Shared/Radius.lean`](Growth1324/Shared/Radius.lean) proves that the limit exists, and both statements about the series.
2. [`Upper.lean`](Growth1324/Upper.lean) explains the upper bound. A random reader writes brackets in the gaps of one forest. Every allowed interleaving with the next forest that ends in the first gives a surviving history. Two estimates of the survival probability give one inequality at every forest. [`Upper/Bound.lean`](Growth1324/Upper/Bound.lean) proves L < 12.
3. [`Lower.lean`](Growth1324/Lower.lean) explains the lower bound. Each allowed interleaving of two forests gets a weight. If L were less than 11.000001, the total at any two given sizes, not both zero, would be at most four. A generating function shows that for some sizes it exceeds four. [`Lower/Bound.lean`](Growth1324/Lower/Bound.lean) proves L ≥ 11.000001.
4. [`GrowthRate.lean`](Growth1324/GrowthRate.lean) puts both bounds together.

The [paper map](docs/paper-map.md) gives the file and the declaration for the results of the paper. Two more pages are for readers of the source: the [rules for files and names](docs/organization.md) and the [description of the tables](docs/data-format.md). The numbers in the tables were found by a search that is not part of the proof.

## Check it

You need Linux on a little-endian machine with Bash, Git, `ps`, Python 3.12 or later, and Lean 4.36.0 with Lake. The first run also needs the network, for Lean, Mathlib and the compiled files of Mathlib.

The theorem is proved in Lean, and you do not have to trust the scripts. [`scripts/generate`](scripts/generate) writes the table files, which hold numbers for the proof. The other scripts test the sources and start the checks. The proof does not rely on any of them. A wrong number from a script can make the build fail. It cannot make Lean accept a false theorem, because Lean checks every inequality that the proof needs.

To check the statement and its examples before generating the tables, start with [`Statement.lean`](Growth1324/Statement.lean). This needs no script and no table.

```sh
lake exe cache get                          # the compiled files of Mathlib
lake build --wfail Growth1324.Statement
```

To check the theorem with Lean's own commands, the table files must be written once before, by Python. They take about 2 GB.

```sh
export LAKE_ARTIFACT_CACHE=false
python3 -I -B scripts/generate              # write the table files
lake exe cache get
lake build --wfail Growth1324 Verify
```

The last command builds the library and [`Verify.lean`](Verify.lean), which fails to compile unless the theorem has exactly the statement written out there, no hypothesis, and no axiom except the three standard ones. Start with an empty `.lake/build`, and look at the output as well as the exit status. A line with the words `PANIC at` is a failure, even if the exit status is 0.

Lean comes with a second check, `leanchecker`. It gives the declarations of one compiled module to the kernel once more. For the module with the main theorem the command is

```sh
lake env leanchecker -v Growth1324.GrowthRate
```

It takes the imported modules as they are, so each of the 4,801 modules with declarations needs a call of its own. [`scripts/replay`](scripts/replay) only starts these calls and records the results. [How the library is checked](docs/verification.md) says what this proves and what it does not.

Lean's own kernel is the only checker that has checked this proof. `leanchecker` uses the same kernel, so it is no second, independent checker.

The quick check reads the source files. It needs no Lean and says nothing about the proof.

```sh
bash scripts/check.sh --quick
```

The full check also runs the tests. Use a separate clean clone with an empty build folder, and change nothing in it during the run. With `--jobs 4`, `scripts/replay` checks four modules at a time.

```sh
export LAKE_ARTIFACT_CACHE=false
lake exe cache get
python3 -I -B scripts/generate
lake build --wfail Growth1324 Verify Tests SerialTests LargeTests LabelTests CloseTests
python3 -I -B scripts/replay --jobs 4
bash scripts/check.sh
```

If Git on your machine rewrites GitHub addresses, run `export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1` in the same shell first. The command `git config --get-regexp insteadof` shows such a rule. With one, Lake writes the stored address of each package again at every call and prints a message. `scripts/replay` takes this extra output for a failure, and calls side by side can stop with `could not lock config file`. Such a stop says nothing about the proof.

After `lake exe cache get` the last command alone makes the whole check too, but then `scripts/replay` checks one module after the other. After the other commands `scripts/check.sh` goes on with their results and compares them with the files.

- **Memory:** in our full run each module of the library was built and checked with a limit of 4 GiB, except one, `Growth1324/Lower/Data/Facts/Slope/Part686`, which had 8 GiB. One test, `Tests/Upper/Keys/Partition`, needs about 7 GiB by itself. Lake chooses how many modules it builds at a time, and the scripts do not limit this. We have not measured how much memory the commands above need in total.
- **Time:** that run used our own scheduler, with up to ten modules at a time, on a Linux machine with 16 processor cores and 64 GB of memory. The build of the library took a little more than 3 hours, and the second check by the kernel about 3 and a half hours. The commands above have not been run as a whole on this version.
- **Disk:** the table files have 2.0 GB and the compiled files about 10.4 GB, without Lean and Mathlib.
- **Slower machines:** `--seconds` and `--memory` are the limits of `scripts/replay` for one module, in seconds and GiB. Without them they are 900 and 8.

The full check writes 2,234 table files with 2,032,096,424 bytes. It builds the library and its tests with warnings as errors. It tests that Lean refuses 30 wrong inputs, and two more items test that Lean refuses a name that was never declared when `autoImplicit` is off. Then the kernel checks each of the 4,801 modules with declarations once more. [What a check needs](docs/verification.md#what-a-check-needs) has more on time and memory.

The check has passed if the exit status is 0 and the last line begins with `FULL CHECK PASSED: all 7 steps`. This line names the commit.

## Citation and licence

To cite the library, see [`CITATION.cff`](CITATION.cff). The licence is Apache 2.0, see [`LICENSE`](LICENSE).
