import Tests.Paper.SecondHalfDefinitions

/-! # The two products of rates, the two sums over pairs and the half turn

Section 4.1, ρ ≤ ρ⁺, then M_{a,b} ≤ M⁺_{a,b} for the sums of (22), and B(T,U) = B(U*,T*). -/

namespace PaperLower
open Domino Domino.Motif Domino.Motif.Bind Domino.Checker.Direct.Cuts
open Finset
noncomputable section

/-- r₀(F) = β. -/
theorem rate_first (F : Forest) : rate F 0 = β := by
  rw [rate_eq F (Nat.zero_le _)]
  change law.actual .nil _ = β
  rw [(law.known Rule.Real.menu.empty).1]
  exact law.virtual _ _

/-- No rate is smaller than β. -/
theorem β_le_rate (F : Forest) {j : ℕ} (hj : j ≤ nodes F) : β ≤ rate F j := by
  rw [rate_eq F hj]
  exact law.above _ _ (Rule.Real.menu.label_spec _).1 _

private theorem shift (f : ℕ → ℝ) (n : ℕ) : ∏ j ∈ Icc 1 n, f j = ∏ j ∈ range n, f (j+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_Icc_succ_top (by omega),ih,prod_range_succ]

/-- r₀(F) = β ≤ r_n(F) and ρ(F) ≤ ρ⁺(F), where n = |F|. The page assumes that no rate is smaller than β. For the law
of the paper this is `β_le_rate`. -/
theorem ρ_le_rhoPlus (F : Forest) :
    rate F 0 = β ∧ β ≤ rate F (nodes F) ∧ ρ F ≤ rhoPlus F := by
  have last := β_le_rate F le_rfl
  refine ⟨rate_first F,last,?_⟩
  have all : ρ F * rate F (nodes F) = rhoPlus F * β := by
    rw [rhoPlus_eq,shift,← rate_first F,ρ]
    exact (prod_range_succ (rate F) (nodes F)).symm.trans (prod_range_succ' (rate F) (nodes F))
  exact le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left last (ρ_pos F).le).trans_eq all) law.positive

/-- M_{a,b} of (22) for an arbitrary number z, with ρ in place of ρ⁺ in `MplusAt`. -/
def MAt (z : ℝ) (a b : ℕ) : ℝ :=
  z^(a+b) * ∑ T ∈ level a, ∑ U ∈ level b, B₂ T U * ρ T.mirror * ρ U

/-- M_{a,b} ≤ M⁺_{a,b} for every z ≥ 0. -/
theorem MAt_le {z : ℝ} (hz : 0 ≤ z) (a b : ℕ) : MAt z a b ≤ MplusAt z a b := by
  have h (F : Forest) : ρ F ≤ rhoPlus F := (ρ_le_rhoPlus F).2.2
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun T _ ↦ sum_le_sum fun U _ ↦ ?_) (pow_nonneg hz _)
  have count : 0 ≤ B₂ T U := Nat.cast_nonneg _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h _) count) (h _) (ρ_pos _).le
    (mul_nonneg count ((ρ_pos _).le.trans (h _)))

/-- M_{a,b} ≤ M⁺_{a,b} at z = 1/g. -/
theorem M_le_Mplus (a b : ℕ) : MAt z a b ≤ Mplus a b :=
  (MAt_le (by norm_num [z,g]) a b).trans_eq (MplusAt_z a b)

private theorem B_cells (T U : Forest) {m n : ℕ} (hT : nodes T = m) (hU : nodes U = n) :
    B₂ T U = multiplicity (cell T hT) (cell U hU) := by
  rw [B₂,Motif.Context.ways]
  change (Nat.card (Motif.Context.Layout T U.mirror.mirror) : ℝ) = _
  rw [Forest.mirror_mirror,← Motif.Context.layouts T U hT hU]

/-- B(T,U) = B(U*,T*), by a half turn. -/
theorem B_half_turn (T U : Forest) : B₂ T U = B₂ U.mirror T.mirror := by
  rw [B_cells T U rfl rfl,B_cells U.mirror T.mirror ((nodes_mirror U).trans rfl)
    ((nodes_mirror T).trans rfl),cell_mirror,cell_mirror,mirror_count]

/-- info: 'PaperLower.β_le_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms β_le_rate
/-- info: 'PaperLower.M_le_Mplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms M_le_Mplus
/-- info: 'PaperLower.ρ_le_rhoPlus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ρ_le_rhoPlus
/-- info: 'PaperLower.MAt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MAt_le
/-- info: 'PaperLower.B_half_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms B_half_turn

end
end PaperLower
