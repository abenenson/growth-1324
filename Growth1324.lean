module

public import Growth1324.Statement
public import Growth1324.Bounds
public import Growth1324.GrowthRate
public import Growth1324.Shared
public import Growth1324.Upper
public import Growth1324.Lower

/-! # The growth rate of the permutations avoiding 1324

`import Growth1324` brings in the whole library. This file declares nothing.

* `Growth1324.Statement` defines the permutations, their number `a n`, and the statement `GrowthRate1324`.
* `Growth1324.Bounds` has the statement `StrongGrowthRate1324` of the main theorem, with `100000000/8803089 < L < 1197/100`,
  and proves what follows from the two bounds.
* `Growth1324.GrowthRate` has the main theorem `strong_growth_rate_1324` and its consequence `growth_rate_1324`.
* The files in `Growth1324.Shared` give the counts `a n`, the limit of their nth roots and the radius of convergence
  of the counting series.
* `Growth1324.Forest`: rows, traces and cuts of plane forests, and tracks in a strip. `Growth1324.Forest.Strip`
  defines the growth rate `L` that both bounds are about.
* `Growth1324.Upper` describes the upper bound. `Growth1324.Upper.Bound` proves `L < 1197/100`.
* `Growth1324.Lower` describes the lower bound. `Growth1324.Lower.ForestTable.Bound` proves `100000000/8803089 < L`. -/
