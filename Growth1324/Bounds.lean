module

public import Growth1324.Forest.Strip
public import Growth1324.Shared.Radius
public import Growth1324.Statement

@[expose] public section

/-! # The growth rate from a lower and an upper bound

This file states the main theorem and proves what follows from the two bounds. It imports neither of their proofs.

* `ForestLowerBound` is the lower bound `100000000/8803089 < L`. `Growth1324.Lower.ForestTable.Bound` proves it.
* `StrongGrowthRate1324` is the statement of the main theorem, with `100000000/8803089 < L < 1197/100`.
* `strong_growth_rate_1324_of_bounds` gives the main theorem from the two bounds.
* `growth_rate_1324_of_strong`: the main theorem implies `GrowthRate1324`, with `11 < L < 12`.
* `growth_rate_1324_of_bounds`: `GrowthRate1324` from any proofs of `11 < L` and `L < 12`.

`Growth1324.GrowthRate` puts in the two proved bounds.
-/

open Filter Topology

namespace Growth1324

/-! ## The statements -/

/-- The lower bound: the growth rate is greater than `100000000/8803089`, which is about 11.3596.
`Forest.Strip.L` is the growth rate: by `Forest.Strip.root_limit` the numbers `a n ^ (1 / n)` converge to it. -/
def ForestLowerBound : Prop := (100000000 : ℝ) / 8803089 < Forest.Strip.L

/-- `GrowthRate1324` with `100000000/8803089` in place of 11 and `1197/100` in place of 12: the numbers `a n ^ (1 / n)`
converge to a real number `L` with `100000000/8803089 < L < 1197/100`, and the series `∑ a n * t ^ n` converges for
`0 < t < 1 / L` and diverges for `t > 1 / L`. This is the statement. `Growth1324.GrowthRate` has the proof. -/
def StrongGrowthRate1324 : Prop :=
  ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
    (100000000 : ℝ) / 8803089 < L ∧ L < 1197 / 100 ∧
    (∀ t : ℝ, 0 < t → t < 1 / L → Summable fun n : ℕ ↦ (a n : ℝ) * t ^ n) ∧
    ∀ t : ℝ, 1 / L < t → ¬ Summable fun n : ℕ ↦ (a n : ℝ) * t ^ n

/-! ## What follows from the bounds -/

/-- A sequence has at most one limit, so every limit of the numbers `a n ^ (1 / n)` is `Forest.Strip.L`. -/
theorem limit_eq_forest {L : ℝ}
    (lim : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L)) : L = Forest.Strip.L :=
  tendsto_nhds_unique lim Forest.Strip.root_limit

/-- The two bounds give the main theorem. That the limit exists is proved, not assumed. -/
theorem strong_growth_rate_1324_of_bounds (lower : ForestLowerBound) (upper : Forest.Strip.L < 1197 / 100) :
    StrongGrowthRate1324 := by
  obtain ⟨L,lim⟩ := exists_limit
  have same := limit_eq_forest lim
  exact ⟨L,lim,same ▸ lower,same ▸ upper,fun _ ↦ summable_of_lt lim,fun _ ↦ not_summable_of_gt lim⟩

/-- The main theorem implies `GrowthRate1324`, because `11 < 100000000/8803089` and `1197/100 < 12`. -/
theorem growth_rate_1324_of_strong (strong : StrongGrowthRate1324) : GrowthRate1324 := by
  obtain ⟨L,lim,above,below,converges,diverges⟩ := strong
  exact ⟨L,lim,lt_trans (by norm_num) above,lt_trans below (by norm_num),converges,diverges⟩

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

end Growth1324
