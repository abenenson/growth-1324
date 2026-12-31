module

public import Growth1324.Shared.Bridges
public import Growth1324.Shared.Radius

/-! # What the two bounds have in common

These files belong to neither bound. They count the permutations, prove that the limit `L` exists, and relate it to the
radius of convergence. This file declares nothing.

## The limit and the radius

* `Count`: the number of permutations of `n` elements that avoid 1324, with small cases.
* `SkewSum`: `a (m + n) ≥ a m * a n`.
* `Limit`: the limit `L` of `a n ^ (1 / n)` exists and is finite, and each of these roots is at most `L`.
* `Radius`: the radius of convergence is `1 / L`.

## Forests and the crossing rule

* `Forest`: plane forests and their words.
* `Coloring`, `Traversal`, `Encoding` recover an avoiding permutation from two forests and two color masks. This bounds `a n`
  from above and makes `L` finite. The upper bound uses the plane forests of `Forest` too.

## Relating the counts

* `Bridges` identifies the public count and root sequence with the `StanleyWilf` versions. `Radius` does the same for
  `Domino`, proves that the public sequence has a limit, and gives the series tests. -/
