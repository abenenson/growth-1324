module

public import Growth1324.Lower.DecoratedStacks.Weights

@[expose] public section

/-! Disintegrate the sum over complete stacks, first by the top row
and then by the outgoing shuffle together with its destination. -/
namespace Growth1324.Lower.DecoratedStacks
open TreeGaps
noncomputable section

variable {r p : ℝ} {F : Forest} {H : ℕ}

def Z (H : ℕ) (F : Forest) (r : ℝ) : ℝ := ∑' c : Chain H F, pay r c

theorem Z_nonneg (hr : 0 < r) (hr' : r < 1) (H : ℕ) (F : Forest) :
    0 ≤ Z H F r := tsum_nonneg fun c => (pay_pos hr hr' c).le

theorem Z_zero (F : Forest) (r : ℝ) : Z 0 F r = if F = [] then 1 else 0 := by
  by_cases e : F = []
  · subst F
    rw [ite_eq_left rfl, Z]
    exact (hasSum_single (f := fun c : Chain 0 [] => pay r c) .last
      (by intro c ne; cases c; exact (ne rfl).elim)).tsum_eq.trans (pay_last r)
  · have : IsEmpty (Chain 0 F) := ⟨fun c => by cases c; exact e rfl⟩
    rw [ite_eq_right e, Z, tsum_empty]

theorem Z_one (hr : r < 1) (F : Forest) : Z 1 F r = B r F :=
  (hasSum_single (f := fun c : Chain 1 F => pay r c) (.step (finalJoin F) .last)
    (fun c ne => (ne (one_chain c)).elim)).tsum_eq.trans (pay_one hr _)

theorem pay_summable (a : Subcritical r p) (H : ℕ) (F : Forest) :
    Summable (fun c : Chain H F => pay r c) := by
  have top : Summable (fun z : Σ G : Forest, Chain H G => pay r z.2) :=
    (stack_bound a H).1.comp_injective (byTop H).injective
  exact top.sigma_factor F

theorem Z_sum (a : Subcritical r p) (H : ℕ) :
    HasSum (fun F => Z H F r) (∑' c : Stack H, reward r c) := by
  have top : HasSum (fun z : Σ G : Forest, Chain H G => pay r z.2)
      (∑' c : Stack H, reward r c) :=
    (byTop H).hasSum_iff.mpr (stack_bound a H).1.hasSum
  exact top.sigma (fun F => (pay_summable a H F).hasSum)

theorem Z_summable (a : Subcritical r p) (H : ℕ) : Summable (fun F => Z H F r) :=
  (Z_sum a H).summable

theorem Z_bound (a : Subcritical r p) (H : ℕ) :
    (∑' F, Z H F r) ≤ ∑' t, majorant (H+2) r p t :=
  (Z_sum a H).tsum_eq.trans_le (stack_bound a H).2

abbrev Next (F : Forest) := Σ G : Forest, Shuffle F G

def byHead (H : ℕ) (F : Forest) : (Σ j : Next F, Chain H j.1) ≃ Chain (H+1) F where
  toFun a := .step a.1.2 a.2
  invFun
    | .step u t => ⟨⟨_, u⟩, t⟩
  left_inv _ := rfl
  right_inv c := by cases c; rfl

theorem Z_head_sum (a : Subcritical r p) (H : ℕ) (F : Forest) :
    HasSum (fun j : Next F => B r F * (V r F j.1 j.2.val * Z H j.1 r)) (Z (H+1) F r) := by
  have all := ((byHead H F).hasSum_iff (f := fun c => pay r c)
    (a := Z (H+1) F r)).mpr (pay_summable a (H+1) F).hasSum
  refine all.sigma ?_
  intro j
  change HasSum (fun t : Chain H j.1 => pay r (.step j.2 t))
    (B r F * (V r F j.1 j.2.val * Z H j.1 r))
  simp only [pay_step (a.lt.trans a.small)]
  exact ((pay_summable a H j.1).hasSum.mul_left (V r F j.1 j.2.val)).mul_left (B r F)

theorem Z_succ (a : Subcritical r p) (H : ℕ) (F : Forest) :
    Z (H+1) F r = B r F * ∑' j : Next F, V r F j.1 j.2.val * Z H j.1 r := by
  simpa only [tsum_mul_left] using (Z_head_sum a H F).tsum_eq.symm

theorem head_summable (a : Subcritical r p) (H : ℕ) (F : Forest) :
    Summable (fun j : Next F => V r F j.1 j.2.val * Z H j.1 r) := by
  have h := (Z_head_sum a H F).summable.mul_left (B r F)⁻¹
  simpa only [inv_mul_cancel_left₀ (B_pos a.pos (a.lt.trans a.small) F).ne'] using h

theorem Z_succ_rows (a : Subcritical r p) (H : ℕ) (F : Forest) :
    Z (H+1) F r = B r F * ∑' G : Forest, ∑' u : Shuffle F G, V r F G u.val * Z H G r := by
  rw [Z_succ a, (head_summable a H F).tsum_sigma]

theorem Z_finite (a : Subcritical r p) (H : ℕ) (F : Forest) (I : Finset (Next F)) :
    B r F * (∑ j ∈ I, V r F j.1 j.2.val * Z H j.1 r) ≤ Z (H+1) F r := by
  rw [Finset.mul_sum]
  have hr := a.lt.trans a.small
  exact sum_le_hasSum I (fun j _ => mul_nonneg (B_pos a.pos hr F).le
    (mul_nonneg (V_pos hr (join_iff.mpr j.2.property.1)).le (Z_nonneg a.pos hr H j.1)))
    (Z_head_sum a H F)

end
end Growth1324.Lower.DecoratedStacks
