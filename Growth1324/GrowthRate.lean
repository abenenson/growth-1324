import Growth1324.Lower.Bound
import Growth1324.Shared.Radius
import Growth1324.Statement
import Growth1324.Upper.Bound

/-! # The growth rate of the permutations avoiding 1324

`growth_rate_1324` is the main theorem. It has no hypothesis.

`growth_rate_1324_of_bounds` is conditional. It assumes that every real limit of the whole sequence
is greater than 11 and that every such limit is less than 12. That the limit exists is proved
separately. The main theorem takes the first bound from `Growth1324.Lower.Bound` and the second one
from `Growth1324.Upper.Bound`.

The number `a n` and the proposition `GrowthRate1324` are defined in `Growth1324.Statement`, which
imports only Mathlib. That the limit exists, and what it says about the series, is proved in
`Growth1324.Shared.Radius`.
-/

open Filter Topology

namespace Growth1324

/-- **Conditional on both bounds.** Let `a n` be the number of permutations of `n` elements that
avoid 1324. Assume that if the numbers `a n ^ (1 / n)` converge to a real number `L`, then `L > 11`,
and that if they converge to `L`, then `L < 12`. Then `GrowthRate1324` holds: the numbers
`a n ^ (1 / n)` converge to a real number `L` with `11 < L < 12`, and the series `∑ a n * t ^ n` has
radius of convergence `1 / L`.

The two bounds are the only assumptions. That the limit exists is proved, not assumed. -/
theorem growth_rate_1324_of_bounds
    (lower : ∀ L : ℝ,
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) → 11 < L)
    (upper : ∀ L : ℝ,
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) → L < 12) :
    GrowthRate1324 := by
  obtain ⟨L,lim⟩ := exists_limit
  exact ⟨L,lim,lower L lim,upper L lim,fun _ ↦ summable_of_lt lim,fun _ ↦ not_summable_of_gt lim⟩

/-- **The growth rate of the 1324-avoiders lies between 11 and 12.** Let `a n` be the number of
permutations of `n` elements that avoid 1324. The numbers `a n ^ (1 / n)` converge to a real number
`L` with `11 < L < 12`, and the series `∑ a n * t ^ n` has radius of convergence `1 / L`. -/
theorem growth_rate_1324 : GrowthRate1324 :=
  -- Each bound is proved for the limit of an equal sequence. A sequence has at most one limit, so
  -- each bound applies to `L`.
  growth_rate_1324_of_bounds
    (fun L lim ↦ by
      rw [roots_eq_domino] at lim
      rw [tendsto_nhds_unique lim Domino.tendsto_ordinary]
      exact lt_of_lt_of_le (by norm_num) lower_end)
    (fun L lim ↦ by
      obtain ⟨M,hM,_,lt⟩ := RealTables.bound_applied
      rw [roots_eq] at lim
      rwa [tendsto_nhds_unique lim hM])

end Growth1324
