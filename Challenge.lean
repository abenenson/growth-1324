module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite

public section

/-! The comparator uses this statement alone. The proof in Solution.lean is checked separately. -/

open Filter Topology

/-- The growth rate of the permutations avoiding 1324 and the convergence of their counting series.
The four positions need not be adjacent. No claim is made at the radius of convergence. -/
theorem Growth1324Comparison.growth_rate_1324 :
    let a (n : ℕ) := Nat.card {π : Equiv.Perm (Fin n) //
      ¬ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ π i < π k ∧ π k < π j ∧ π j < π l}
    ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
      (100000000 : ℝ) / 8803089 < L ∧ L < 1197 / 100 ∧
      (∀ t : ℝ, 0 < t → t < 1 / L → Summable fun n : ℕ ↦ (a n : ℝ) * t ^ n) ∧
      ∀ t : ℝ, 1 / L < t → ¬ Summable fun n : ℕ ↦ (a n : ℝ) * t ^ n := by
  sorry
