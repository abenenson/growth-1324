module

public import Growth1324.Bounds
public import Growth1324.Lower.ForestTable.Bound
public import Growth1324.Upper.Bound

@[expose] public section

/-! # The growth rate of the permutations avoiding 1324

`strong_growth_rate_1324` is the main theorem: the limit `L` of the numbers `a n ^ (1 / n)` exists,
`100000000/8803089 < L < 1197/100`, and the series `∑ a n * t ^ n` has radius of convergence `1 / L`.
`growth_rate_1324` has the bounds 11 and 12 and follows from it. Neither theorem has a hypothesis.

The number `a n` and the proposition `GrowthRate1324` are defined in `Growth1324.Statement`, which imports only Mathlib.
The proposition `StrongGrowthRate1324` and the steps from the bounds to both theorems are in `Growth1324.Bounds`.
-/

namespace Growth1324

/-- The lower bound: the growth rate is greater than `100000000/8803089`. -/
theorem forest_lower_bound : ForestLowerBound :=
  Lower.ForestTable.forest_lower_bound

/-- **The main theorem.** Let `a n` be the number of permutations of `n` elements that avoid 1324. The numbers
`a n ^ (1 / n)` converge to a real number `L` with `100000000/8803089 < L < 1197/100`, and the series `∑ a n * t ^ n` has
radius of convergence `1 / L`. -/
theorem strong_growth_rate_1324 : StrongGrowthRate1324 :=
  strong_growth_rate_1324_of_bounds forest_lower_bound Upper.upper_bound

/-- The growth rate of the 1324-avoiders lies between 11 and 12: the numbers `a n ^ (1 / n)` converge to a real number
`L` with `11 < L < 12`, and the series `∑ a n * t ^ n` has radius of convergence `1 / L`. -/
theorem growth_rate_1324 : GrowthRate1324 :=
  growth_rate_1324_of_strong strong_growth_rate_1324

end Growth1324
