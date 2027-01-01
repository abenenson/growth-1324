# How the library is organized

```text
README.md            what is proved, how to read it, how to check it
CITATION.cff         how to cite the library
formalization.yaml   project metadata for Palomar
LICENSE              Apache 2.0
Growth1324.lean      the one import, without declarations
Growth1324/          the library
Verify.lean          the final theorems written out, their types, and what every declaration depends on
Challenge.lean       the main theorem over Mathlib alone, without a proof
Solution.lean        the same statement, proved with the library. comparator.json names both for `lake comparator`
Tests/               uses of the final theorems, small cases and refused inputs. The library imports none of them
data/                the list of modules and the two stored tables
scripts/             check.sh and its parts
docs/                paper-map.md, organization.md and verification.md
paper/               the paper, growth-1324.pdf, and its source, growth-1324.tex
timestamps/          signed evidence for the files of v2.0.0
.github/             the Lean checks and a manual Palomar preflight
```

## The library

| Files | Contents |
| --- | --- |
| `Statement` | the permutations that avoid 1324, their number `a n`, and the statement with 11 and 12. It imports only Mathlib |
| `Bounds` | the statement of the main theorem, and what follows from the two bounds |
| `GrowthRate` | the main theorem `strong_growth_rate_1324` and its consequence `growth_rate_1324` |
| `Shared` | the limit of `a n ^ (1 / n)`, and the radius of convergence |
| `Forest` | plane forests as rows of brackets, tracks in a strip, the growth rate `Forest.Strip.L`, and the entropy formula |
| `Upper` | the upper bound. [`Upper.lean`](../Growth1324/Upper.lean) explains its folders |
| `Lower` | the lower bound. [`Lower.lean`](../Growth1324/Lower.lean) explains its folders, and `Lower/ForestTable` has the stored certificate with its tests |

## The two stored tables

| File | Bytes | Read by | Contents |
| --- | --- | --- | --- |
| `data/upper-table.json` | 15,477 | `Upper.Table.Given` | three numbers, for each of 512 states a probability, a number and a price, and the bound 1197/100 |
| `data/lower-table.txt` | 2,387,571 | `Lower.ForestTable.Data` | integers. The comment in `Lower/ForestTable/Reader.lean` describes their order |

Commands in Lean read these files while the library is compiled and hand the numbers to the kernel as definitions. No proof relies on these commands. What the proofs use about the numbers are theorems, and the kernel proves them by a calculation of its own.

The table of the lower bound has 411 coordinates. One injective list names them, and the same list is used for the inputs, for the outputs, and for the theorem that extends a vector by zero to all other shapes. The table also has the rows and the integer inequalities that are tested.

## Rules

`scripts/check.sh --quick` tests these rules. Of rule 7 it tests the form of the import lines and that each file has the form recorded in the module list.

1. `Statement` imports only Mathlib. `Upper` and `Lower` never import each other. Both use `Forest`, and `Forest` imports neither of them.
2. `Shared` holds what belongs to neither bound. For the public count and its sequence of roots, `Shared.Bridges` gives the equalities with the `StanleyWilf` versions and `Shared.Radius` those with the `Domino` versions.
3. Nothing in the library imports `Tests`.
4. A folder shows at most twelve names. There are five exceptions in the lower bound: `Lower` itself, `Lower/ForestTable`, `Lower/MaskedJoins`, `Lower/RoundedParents` and `Lower/TreeCoefficients`.
5. No module with declarations has a name that is a prefix of another module's name, except the files in the set `HEADS` of `scripts/check_files.py`. Such a file stands beside the folder of the same name in `Forest` or `Lower`, imports what is in it, and has the last results.
6. `import Growth1324` loads every module of the library, and the default targets of the lakefile build every module and `Verify`.
7. Every tracked Lean file starts with `module`. Public imports make declarations available downstream. The table commands use meta imports for code they run during elaboration. The bodies of the generated numbers are exposed so later modules can compute with them.
8. Only three files of the library and tests may read another file: the two readers of the tables, and `Verify.lean`, which reads the list of modules.

## The list of modules

[`data/modules.tsv`](../data/modules.tsv) has one line for each module of the library. `scripts/check.sh` compares it with the files, and `Verify.lean` compares it with the modules that Lean has loaded, both ways.

| Column | Meaning |
| --- | --- |
| module | full name |
| kind | `statement`, `overview`, `proof`, `codec` for reading a stored table, `table` for definitions of stored numbers, `facts` for theorems that the kernel proves about them by calculation |
| imports | `module` for every file |
| condition | `supplementary`, or empty |

`supplementary` means that `GrowthRate` does not need the module. It is built and checked like all others. The only one is `Lower.ForestTable.Exchange`. Swapping entries 0 and 1 of the coordinate list makes the claims fail to be closed.

## Libraries in the lakefile

Lake builds each module with the options of one library. `Growth1324` takes the modules that no other library names.

- `UpperTable` and `LowerTable` have the modules that read a stored table. Each needs its table as an input, so Lake builds the module again if the table changes. The commands locate the package root from the source file that calls them, `Given.lean` or `Data.lean`. A project that imports the library needs no tables of its own.
- `LowerTable` and `LowerChecks` set `-DElab.async=false`. Then the proofs of a file are elaborated one after the other, which needs less memory. `Verify.lean` sets this option itself, so that its checks run in order.
- `Challenge` and `Solution` have the files `Challenge.lean` and `Solution.lean`, which no other module imports. The default targets leave them out.
- `Tests` has the tests, except two files that Lean has to refuse. See [`Tests/README.md`](../Tests/README.md).
