module

public import Growth1324.Shared.Bridges
public import Growth1324.Shared.Radius
public import Growth1324.Shared.TableCommands

/-! # What the two bounds have in common

Section 2 of the paper. A file is here only if both `Upper` and `Lower` use it, or if such a file or the final
theorem needs it. The one exception is `RawNat`. This file declares nothing.

## The limit and the radius

* `Count`: the number of permutations of `n` elements that avoid 1324, with small cases.
* `SkewSum`: `a (m + n) ≥ a m * a n`.
* `Limit`: the limit `L` of `a n ^ (1 / n)` exists and is finite, and `a n ≤ L ^ n` (`Domino.avCount_le_pow`).
* `Radius`: the radius of convergence is `1 / L`.

## Forests and the crossing rule

* `Forest`: plane forests and their reading orders.
* `Coloring`, `Traversal`, `Encoding` recover an avoiding permutation from two forests and two color masks. This bounds `a n`
  from above and makes `L` finite.

The crossing rule itself is proved for each bound, for the forests used there. See `docs/paper-map.md`.

## Relating the counts

* `Bridges` identifies the public count and root sequence with the `StanleyWilf` versions. `Radius` does the same for
  `Domino`, proves that the public sequence has a limit, and gives the series tests.

## Reading byte files

* `TableCommands`: commands that turn a file of bytes into a term. The kernel checks the term, so these
  commands need not be trusted. See `docs/data-format.md`.
* `RawNat`: the same for a part of a file. Only the upper bound uses this reader. It sits beside `TableCommands` but is
  imported separately. -/
