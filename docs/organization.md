# How the library is organized

```text
README.md            what is proved, how to read it, how to check it
CITATION.cff         how to cite the library
LICENSE              Apache 2.0
Growth1324.lean      the one import, without declarations
Growth1324/          the library
Verify.lean          the theorem written out, its type, and what every declaration depends on
Tests/               small cases and refused inputs. The library imports none of them
data/                the list of modules, the manifest of the byte files, some byte files and ten text files
raw/                 the other byte files
scripts/             check.sh and its parts, generate and replay
docs/                paper-map.md, organization.md, verification.md and data-format.md
paper/               the paper, growth-1324.pdf, and its source, growth-1324.tex
.github/             the workflow that checks the repository on GitHub
```

## Rules

`scripts/check.sh --quick` tests rules 1 and 3 to 6. Of rule 7 it tests the form of the import lines and that each file has the form recorded in the module list. It cannot tell which files are new, and it does not look for a `public` that is missing.

1. `Statement` imports only Mathlib. `Upper` and `Lower` never import each other.
2. `Shared` holds what both bounds use, together with what those files and the final theorem need. The one exception is `Shared.RawNat`, a reader of byte files that only `Upper` uses. For the public count and its sequence of roots, `Shared.Bridges` gives the equalities with the `StanleyWilf` versions and `Shared.Radius` those with the `Domino` versions.
3. Nothing in the library imports `Tests`.
4. A folder shows at most twelve names. Numbered parts do not count. They sit in a folder of their own, beside at most one `Table.lean`. There are two exceptions: `Lower/Finite` has sixteen folders, and `Lower/Data/Facts` has fifteen.
5. No module with declarations has a name that is a prefix of another module's name.
6. `import Growth1324` loads every module of the library.
7. **New files use the module system:** they start with `module`, and their imports are `public import`. An import that only brings commands is `meta import`. A file with the keyword cannot import one without it. The files without it are `GrowthRate`, most of `Upper`, and the overviews `Upper` and `Growth1324`. The module list names each one, and `allowNonModules` in the lakefile lets them import Mathlib without a warning.

Tables are grouped by what reads them. The fine and the coarse tier have parallel folders with different numbers of parts.

## Names

- A table that is cut into parts is a folder `X` with `Part000`, `Part001`, … and, if something joins them, `Table.lean`. The joining file is never `X.lean`, because `X` would be a prefix of `X.Part000`. See [verification.md](verification.md).
- **The files under `Data/Facts` hold theorems about the stored numbers, grouped by test.** Some of them also define the numbers that they check, for example the intervals for the slope and the blocks of sources. The other `Data` folders hold the numbers themselves.
- The 80 values of s' in the lower bound have the numbers 0 to 79. Number i stands for s' = (i − 14)/20.
- The namespaces inside the files are older than the file names and differ from them.

## The list of modules

[`data/modules.tsv`](../data/modules.tsv) has one line for each module of the library. `scripts/check.sh` compares it with the files, and `Verify.lean` compares it with the modules that Lean has loaded, both ways.

| Column | Meaning |
| --- | --- |
| module | full name |
| kind | `statement`, `overview`, `proof`, `codec` for reading stored bytes, `table` for stored numbers, `facts` for theorems about them |
| imports | `module` if the file uses the module system, otherwise `plain` |
| condition | `supplementary`, or empty |

`supplementary` means that `GrowthRate`, the file with the main theorem, does not need the module. It is built and checked like all others.

## Libraries in the lakefile

Lake builds each module with the options of one library. `Growth1324` takes the modules that no other library names. The others hold the modules that need another option or that read byte files, and most modules are in one of them, `Serial`. Their lists are in [`lakefile.toml`](../lakefile.toml).

- `-DElab.async=false` elaborates the proofs of a file one after the other. That needs less memory. `Verify.lean` sets this option itself, so that its checks run in order.
- `-M 6000` stops Lean above 6000 MB. Only `LargeFacts` and `LargeTests` have this limit, with one module each. The other libraries have no memory limit of their own. Lean counts the compiled files that it has mapped, so a module can come to such a limit although it needs much less memory itself. It is a weak argument, so changing it builds nothing again.
- `--plugin` loads the compiled commands of `Shared/TableCommands.lean` or `Shared/RawNat.lean`, which read byte files.
