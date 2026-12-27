import Tests.Paper.FirstHalf
import Tests.Paper.Units

/-! # The inequality for Λ in the plan of the proof

Section 4.1, (23). -/

namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts Finset
noncomputable section

/-- A path with n vertices. -/
private def pathForest : ℕ → Forest
  | 0 => .nil
  | n+1 => .node (pathForest n) .nil

private theorem pathForest_nodes (n : ℕ) : nodes (pathForest n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change nodes (pathForest n) + 0 + 1 = n + 1
    rw [ih,add_zero]

/-- There is a forest of every size. -/
theorem level_nonempty (n : ℕ) : (level n).Nonempty := by
  refine ⟨pathForest n,mem_filter.mpr ⟨mem_layer.mpr ?_,pathForest_nodes n⟩⟩
  rw [pathForest_nodes]
  exact Nat.lt_succ_self n

theorem Mplus_pos (a b : ℕ) : 0 < Mplus a b := by
  have hz : 0 < z := by norm_num [z,g]
  refine mul_pos (pow_pos hz _) (sum_pos (fun T _ ↦ sum_pos (fun U _ ↦ ?_) (level_nonempty b)) (level_nonempty a))
  exact mul_pos (mul_pos (Column.shuffles_pos _) (rhoPlus_pos _)) (rhoPlus_pos _)

theorem Λ_pos (a b : ℕ) : 0 < Λ a b := by
  rw [Λ_eq]
  exact pow_pos (div_pos (Mplus_pos a b) (by norm_num)) 2

/-- (23), (eq:plan): suppose that (L1)–(L3) hold and L < g. For sizes (a,b) ≠ (0,0) and every t > 0 there is a
constant K such that m log Λ ≤ 2m(a+b) log(1+t) + K m^{2/3} for all m ≥ 1. Here Λ > 0, so the logarithm is meaningful.

On the page this is a step on the way to Proposition 14, which says that Λ ≤ 1. In Lean it is proved from
Proposition 14. -/
theorem eq_plan (h₁ : L1) (h₂ : L2) (h₃ : L3) (low : Domino.stanleyWilf1324 < g) {a b : ℕ}
    (ne : (a,b) ≠ (0,0)) :
    0 < Λ a b ∧ ∀ t : ℝ, 0 < t → ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m →
      m * Real.log (Λ a b) ≤ 2 * m * (a+b) * Real.log (1+t) + K * (m : ℝ)^((2:ℝ)/3) := by
  refine ⟨Λ_pos a b,fun t ht ↦ ⟨0,fun m _ ↦ ?_⟩⟩
  have le : Λ a b ≤ 1 := by
    rw [Λ_eq]
    refine pow_le_one₀ (div_pos (Mplus_pos a b) (by norm_num)).le ?_
    exact (div_le_one (by norm_num)).mpr (proposition14 h₁ h₂ h₃ low a b ne)
  have left : (m : ℝ) * Real.log (Λ a b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (Real.log_nonpos (Λ_pos a b).le le)
  have right : 0 ≤ 2 * (m : ℝ) * (a+b) * Real.log (1+t) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  rw [zero_mul,add_zero]
  exact left.trans right

/-- info: 'PaperLower.eq_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_plan

end
end PaperLower
