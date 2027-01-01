module

public import Growth1324.Shared.Radius

@[expose] public section

/-! # The limit and the radius of convergence in one statement -/

open Filter Topology
open Growth1324 (a)
open Domino (stanleyWilf1324)

/-- The real number `stanleyWilf1324` is L. It is the limit of the numbers
a_n^(1/n), and a_n ≤ L^n for every n ≥ 0. With R = 1/L the series ∑ a_n t^n converges for
0 < t < R and diverges for t > R. -/
theorem Tests.limit_and_radius :
    Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 stanleyWilf1324) ∧
    0 < stanleyWilf1324 ∧
    (∀ n : ℕ, (a n : ℝ) ≤ stanleyWilf1324 ^ n) ∧
    (∀ t : ℝ, 0 < t → t < 1 / stanleyWilf1324 → Summable fun n : ℕ ↦ (a n : ℝ) * t ^ n) ∧
    ∀ t : ℝ, 1 / stanleyWilf1324 < t → ¬ Summable fun n : ℕ ↦ (a n : ℝ) * t ^ n := by
  have lim : Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 stanleyWilf1324) := by
    rw [Growth1324.roots_eq_domino]
    exact Domino.tendsto_ordinary
  refine ⟨lim,Growth1324.limit_pos lim,fun n ↦ ?_,
    fun t ht lt ↦ Growth1324.summable_of_lt lim ht lt,
    fun t gt ↦ Growth1324.not_summable_of_gt lim gt⟩
  rcases Nat.eq_zero_or_pos n with zero | pos
  · subst zero
    have one : (a 0 : ℝ) = 1 := by rw [Growth1324.first_counts.1,Nat.cast_one]
    exact (one.trans (pow_zero stanleyWilf1324).symm).le
  have root : ((a n : ℝ) ^ (1 / (n : ℝ))) ^ n = a n := by
    rw [one_div,Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) pos.ne']
  exact root.symm.le.trans (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Growth1324.root_le_limit lim n) n)

/-- info: 'Tests.limit_and_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.limit_and_radius
