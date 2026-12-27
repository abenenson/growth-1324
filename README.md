# The growth rate of 1324-avoiding permutations lies between 11 and 12

[![Lean CI](https://github.com/abenenson/growth-1324/actions/workflows/lean.yml/badge.svg)](https://github.com/abenenson/growth-1324/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/growth-1324)](https://github.com/abenenson/growth-1324/releases/latest)

**The growth rate of the permutations that avoid 1324 exists, and it is greater than 11 and less than 12.**

Adam Benenson · [Paper (PDF)](paper/growth-1324.pdf) · [TeX source](paper/growth-1324.tex) · [Paper on Zenodo](https://doi.org/10.5281/zenodo.25663351) · [How the library is checked](docs/verification.md) · [Citation](CITATION.cff) · [Apache 2.0](LICENSE)

This repository has the paper and a complete proof of its main theorem in Lean 4.

## The theorem

A permutation contains **1324** if it has four entries, read from left to right, that are ordered by size like 1, 3, 2, 4. They need not be adjacent. For example, **2 4 1 3 5** contains the pattern, because of the entries 2, 4, 3 and 5.

Let $a_n$ be the number of permutations of length $n$ that avoid this pattern. From $n=0$ on these numbers are $1,1,2,6,23,103,\ldots$

**Main theorem.** The limit $L=\lim_{n\to\infty}a_n^{1/n}$ exists, and

$$11 \lt L \lt 12.$$

The series $\sum_{n\ge 0} a_n t^n$ converges for $0\lt t\lt 1/L$ and diverges for $t\gt 1/L$.

## Earlier bounds

| | Lower bound | Upper bound |
| --- | --- | --- |
| Strongest journal bounds known to us, by Bevan, Brignall, Elvey Price and Pantone | 10.271012 | 13.5 |
| Magnus, public report of December 2026, with a proof in Lean | 10.758 | 12.489962 |
| **This paper** | **11.000001** | **11.999** |

The report of Magnus builds on work of Gu, Du and Tiruviluamala, among others. Bevan, Brignall, Elvey Price and Pantone showed how to cut a permutation that avoids 1324 into a staircase of pieces, and Gu described the pieces by plane forests. The paper has the references and a detailed comparison.

## Read the statement in Lean

[`Statement.lean`](Growth1324/Statement.lean) has every definition that the theorem uses, and it imports only Mathlib. It also proves that its definition of avoiding 1324 is the usual one and that the first six numbers are those above.

```lean
import Growth1324

example : Growth1324.GrowthRate1324 := Growth1324.growth_rate_1324
#print axioms Growth1324.growth_rate_1324
```

`GrowthRate1324` is the proposition, and the theorem `growth_rate_1324` takes no arguments. [`Verify.lean`](Verify.lean) writes the statement out in full and allows only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Follow the proof

The upper bound cuts a permutation into pieces that are described by plane forests, and the lower bound builds permutations from such pieces. How two neighbouring pieces interleave decides whether they form a 1324.

1. [`Shared.lean`](Growth1324/Shared.lean) lists what both bounds use. [`Shared/Radius.lean`](Growth1324/Shared/Radius.lean) proves that the limit exists, and both statements about the series.
2. [`Upper.lean`](Growth1324/Upper.lean) explains the upper bound. A random reader writes brackets in the gaps of one forest. Every allowed interleaving with the next forest that ends in the first gives a surviving history. Two estimates of the survival probability give one inequality at every forest. [`Upper/Bound.lean`](Growth1324/Upper/Bound.lean) proves L < 12.
3. [`Lower.lean`](Growth1324/Lower.lean) explains the lower bound. Each allowed interleaving of two forests gets a weight. If L were less than 11.000001, the total at any two given sizes, not both zero, would be at most four. A generating function shows that for some sizes it exceeds four. [`Lower/Bound.lean`](Growth1324/Lower/Bound.lean) proves L ≥ 11.000001.
4. [`GrowthRate.lean`](Growth1324/GrowthRate.lean) puts both bounds together.

The [paper map](docs/paper-map.md) leads from the results of the paper to their Lean names.

Every numbered theorem, proposition and lemma of the paper, and every numbered formula that makes a claim, is proved in Lean in the form in which it is printed. The table in [`Tests/README.md`](Tests/README.md#statements-from-the-paper) leads from each of these numbers to its theorem. Steps of the written proofs that have no number are not listed there, and some of them go another way in Lean.

For readers of the source there are the [rules for files and names](docs/organization.md) and the [description of the tables](docs/data-format.md).

## Check it

To check the statement and its examples, you need Lean 4.36.0 with Lake and no script or table.

```sh
lake exe cache get                          # the compiled files of Mathlib
lake build --wfail Growth1324.Statement
```

To check the whole theorem, you also need Linux on a little-endian machine and Python 3.12 or later. Python first writes about 2 GB of table files. Begin with an empty `.lake/build`.

```sh
export LAKE_ARTIFACT_CACHE=false
python3 -I -B scripts/generate              # write the table files
lake exe cache get
lake build --wfail Growth1324 Verify
```

This is a large computation. In our own run the build took a little more than 3 hours, with up to ten modules at a time. Each module had a memory limit of 4 GiB, and one had 8 GiB. Lake alone decides how many modules it builds at a time, so a small machine can run out of memory. A line with the words `PANIC at` is a failure, even if the exit status is 0.

You do not have to trust the scripts. The numbers in the tables were found by a search that is not part of the proof, and Lean checks every inequality that the proof needs. A wrong number can make the build fail, but it cannot make Lean accept a false theorem. Lean's own kernel is the only checker that has checked this proof.

[How the library is checked](docs/verification.md) has the full check with all tests, a second pass of the kernel over every library module with declarations, and what they need in time, memory and disk.

## Citation and licence

To cite the paper or the library, see [`CITATION.cff`](CITATION.cff). The [software archive](https://doi.org/10.5281/zenodo.25680426) has a DOI of its own. The licence is Apache 2.0, see [`LICENSE`](LICENSE).
