import Growth1324.Statement
import Growth1324.GrowthRate
import Growth1324.Shared
import Growth1324.Upper
import Growth1324.Lower

/-! # The growth rate of the permutations avoiding 1324

`import Growth1324` brings in the whole library. This file declares nothing.

* `Growth1324.Statement` defines the permutations, their number `a n`, and the statement `GrowthRate1324`.
* `Growth1324.GrowthRate` proves it: `growth_rate_1324 : GrowthRate1324`. This theorem has no hypothesis.
* `Growth1324.Shared`, `Upper` and `Lower` describe the argument, in the order of the paper: first what the two
  bounds have in common, then each bound.

The bound `11 < L` comes from `Growth1324.Lower.Bound`, and `L < 12` from `Growth1324.Upper.Bound`. -/
