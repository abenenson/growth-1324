import Tests.Paper.SecondHalfDefinitions

/-! # Section 5.1, the inequality (40), (eq:statistic), for the statistic μ -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
noncomputable section

theorem ϖ_pos (H : Forest) : 0 < ϖ H := (Eight.positive H).trans_eq (ϖ_eq H).symm

theorem σ_pos (F : Forest) : 0 < σ F := (Eight.mass_pos F).trans_eq (σ_eq F).symm

/-- The sum over the vertices, taken for each of the three parts of μ. -/
theorem μ_parts (c : ℝ) (F : Forest) :
    μ c F = c * nodes F - Real.log (σ F) + ((childForests F).map (rootSum .nil)).sum := by
  induction F with
  | nil => simp [μ,σ,childForests,nodes]
  | node H G ihH ihG =>
    rw [μ_node,ihH,ihG,σ_node,Real.log_mul (mul_pos (ϖ_pos H) (σ_pos H)).ne' (σ_pos G).ne',
      Real.log_mul (ϖ_pos H).ne' (σ_pos H).ne',childForests,nodes]
    simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    push_cast
    ring

/-- Equation (40), (eq:statistic), μ(F) ≤ (c - log β)|F| + log(ρ(F)/σ(F)). -/
theorem eq_statistic (c : ℝ) (F : Forest) :
    μ c F ≤ (c - Real.log β) * nodes F + Real.log (ρ F / σ F) := by
  rw [Real.log_div (ρ_pos F).ne' (σ_pos F).ne',eq_charges,μ_parts]
  linarith [rootSum_nonneg .nil F]

/-- info: 'PaperLower.eq_statistic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_statistic

end
end PaperLower
