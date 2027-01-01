# The growth rate of 1324-avoiding permutations lies between 11.359 and 11.97

[![Lean CI](https://github.com/abenenson/growth-1324/actions/workflows/lean.yml/badge.svg)](https://github.com/abenenson/growth-1324/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/growth-1324)](https://github.com/abenenson/growth-1324/releases/latest)

**The growth rate of the permutations that avoid 1324 exists, and it is greater than 11.359 and less than 11.97.**

Adam Benenson · [Paper (PDF)](paper/growth-1324.pdf) · [TeX source](paper/growth-1324.tex) · [Paper on Zenodo](https://doi.org/10.5281/zenodo.25663351) · [How the library is checked](docs/verification.md) · [Citation](CITATION.cff) · [Apache 2.0](LICENSE)

This repository has the paper and a complete proof of its main theorem in Lean 4.

## The theorem

A permutation contains **1324** if it has four entries, read from left to right, that are ordered by size like 1, 3, 2, 4. They need not be adjacent. For example, **2 4 1 3 5** contains the pattern, because of the entries 2, 4, 3 and 5.

Let $a_n$ be the number of permutations of length $n$ that avoid this pattern. From $n=0$ on these numbers are $1,1,2,6,23,103,\ldots$

**Main theorem.** The limit $L=\lim_{n\to\infty}a_n^{1/n}$ exists, and

$$\frac{100000000}{8803089} \lt L \lt \frac{1197}{100}.$$

The lower end is $11.3596\ldots$ The series $\sum_{n\ge 0} a_n t^n$ converges for $0\lt t\lt 1/L$ and diverges for $t\gt 1/L$.

## Earlier bounds

| | Lower bound | Upper bound |
| --- | --- | --- |
| Strongest journal bounds known to us, by Bevan, Brignall, Elvey Price and Pantone | 10.271012 | 13.5 |
| Magnus and magnusButler, public reports of December 2026, with a proof in Lean | 10.758 | 12.477359 |
| Version 3 of this paper | 11.000001 | 11.999 |
| **This version** | **11.359** | **11.97** |

The reports of Magnus and magnusButler build on work of Gu, Du and Tiruviluamala, among others. Bevan, Brignall, Elvey Price and Pantone showed how to cut a permutation that avoids 1324 into a staircase of pieces, and Gu described the pieces by plane forests. The paper has the references and a detailed comparison.

## Read the statement in Lean

[`Statement.lean`](Growth1324/Statement.lean) defines the numbers $a_n$ and imports only Mathlib. It also proves that its definition of avoiding 1324 is the usual one and that the first six numbers are those above. [`Bounds.lean`](Growth1324/Bounds.lean) states the main theorem as `StrongGrowthRate1324`, and [`GrowthRate.lean`](Growth1324/GrowthRate.lean) proves it.

```lean
import Growth1324

example : Growth1324.StrongGrowthRate1324 := Growth1324.strong_growth_rate_1324
```

[`Verify.lean`](Verify.lean) writes out both statements, with the limit down to the permutations and the two clauses on the series with the numbers $a_n$ of `Statement.lean`. It allows only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. [`Challenge.lean`](Challenge.lean) has the whole statement over Mathlib alone.

## Use it in your own project

v2.1.0 proves the same theorem from the same tables as v2.0.0, the version described in the paper. The library now uses Lean’s module system and reads both tables from its own package, so you need no copy of `data/`.

Use Lean 4.36.0 and add the following to your `lakefile.toml`.

```toml
[[require]]
name = "Growth1324"
git = "https://github.com/abenenson/growth-1324"
rev = "v2.1.0"
```

After `lake update` and `lake exe cache get`, `import Growth1324` gives you the theorem.

Some compiler-generated proof names have changed, and the metaprogram `Growth1324.Lower.ForestTable.Reader.terms` now takes an optional package root.

## Follow the proof

A permutation that avoids 1324 can be cut into pieces that are described by plane forests. How two neighbouring pieces interleave decides whether they form a 1324. Both bounds look at long chains of such forests.

1. [`Shared.lean`](Growth1324/Shared.lean) lists what both bounds use. [`Shared/Radius.lean`](Growth1324/Shared/Radius.lean) proves that the limit exists, and both statements about the series.
2. [`Forest/StationaryLower.lean`](Growth1324/Forest/StationaryLower.lean) has the part of the [entropy formula](https://doi.org/10.5281/zenodo.25804284) for $L$ that the upper bound uses. It describes two neighbouring forests in an endless random chain.
3. [`Upper.lean`](Growth1324/Upper.lean) explains the upper bound. A random reader goes along one forest and writes the other. The probability that it never breaks the rule is at most a constant times a product of prices, and the prices cancel because both forests have the same law. [`Upper/Bound.lean`](Growth1324/Upper/Bound.lean) proves the bound.
4. [`Lower.lean`](Growth1324/Lower.lean) explains the lower bound. Unmatched brackets are inserted into a chain, at the places where nothing is pending, and a count of the resulting words bounds a weighted sum over all chains with a given number of forests. If $L$ were too small, a system of 411 polynomial inequalities in 411 unknowns would have a solution that is not too close to zero. A certificate in integers shows that it has none. [`Lower/ForestTable/Bound.lean`](Growth1324/Lower/ForestTable/Bound.lean) proves the bound.
5. [`GrowthRate.lean`](Growth1324/GrowthRate.lean) puts both bounds together.

[`docs/paper-map.md`](docs/paper-map.md) leads from the steps of the proof to the names in Lean.

Every numbered theorem, proposition, lemma and corollary of the paper, and every numbered formula that makes a claim, is proved in Lean in the form in which it is printed. The table in [`Tests/README.md`](Tests/README.md#statements-from-the-paper) leads from each of these numbers to its theorem.

## Check it

The [toolchain](lean-toolchain) pins Lean 4.36.0. With Git, Bash, Python 3.12 or later and elan installed, run these commands on Linux from the root of a fresh clone.

```sh
lake exe cache get
lake build
bash scripts/check.sh
```

The build covers every module of the library. In our run it took 6 minutes with two threads and needed at most 6.4 GiB of memory. The compiled files take about 0.8 GB. The full check then took 7.6 minutes and needed at most 9.8 GiB. The proofs do not depend on the scripts.

The bounds rest on two small tables in this repository, [`data/upper-table.json`](data/upper-table.json) (15 KB) for the upper bound and [`data/lower-table.txt`](data/lower-table.txt) (2.4 MB) for the lower bound. While Lean compiles the library, short programs written in Lean work out further numbers from them, and the kernel checks every inequality that the proof needs. The numbers in the tables were found by a search that is not part of the proof. Neither the tables nor the programs have to be trusted. A wrong number can make the build fail, but it cannot make Lean accept a false theorem.

[`Challenge.lean`](Challenge.lean) imports only Mathlib and states the main theorem, with `sorry` in place of the proof. [`Solution.lean`](Solution.lean) proves the same statement with the library. Compare the two on Linux with bubblewrap and user namespaces enabled.

```sh
lake comparator
```

This uses Lean's own kernel. To run the comparison with all six checkers, follow the [verification guide](docs/verification.md#compare-challenge-and-solution).

All six checkers that come with Lean 4.37.1 accepted the full library export (2.57 GiB). They read only the finished proofs and do not run the programs that prepared them. We ran the checkers one at a time. The largest job, including the hash check, peaked at 11,109 MiB.

[Full verification commands and results](docs/verification.md)

DigiCert and FreeTSA timestamped a list of SHA-256 digests for [v2.0.0](https://github.com/abenenson/growth-1324/tree/v2.0.0) on 31 December 2026. Run the [timestamp checks](timestamps/README.md) in a checkout of that version.

## Earlier versions

[Version 1.1.0](https://github.com/abenenson/growth-1324/tree/v1.1.0) has the first proof of $11 \lt L \lt 12$, with its tables. Version 2 replaces the proofs of both bounds.

## Citation and licence

To cite the paper or the library, see [`CITATION.cff`](CITATION.cff). The [software archive](https://doi.org/10.5281/zenodo.25680426) has a DOI of its own. The licence is Apache 2.0, see [`LICENSE`](LICENSE).
