import Tests.Paper.PlanInequality

/-! # Bundles of units and their credits

Section 4.6, "Units", "Bundles" and (36). -/

namespace PaperLower
open Domino Domino.Motif
open Finset
noncomputable section

variable {a b m : ℕ}

/-! ### The law of a unit -/

theorem unit_weight_pos (u : UnitOf a b) : 0 < UnitOf.q u := by
  have hz : 0 < z := by norm_num [z,g]
  exact pow_pos hz _

theorem bar_bar (u : UnitOf a b) : UnitOf.bar (UnitOf.bar u) = u := rfl

/-- ℙ(𝔲) = q(𝔲) e^{ℓ(𝔲)+ℓ(𝔲̄)} / Λ. -/
def unitLaw (u : UnitOf a b) : ℝ :=
  UnitOf.q u * Real.exp (UnitOf.credit u + UnitOf.credit (UnitOf.bar u)) / Λ a b

theorem unitLaw_pos (u : UnitOf a b) : 0 < unitLaw u :=
  div_pos (mul_pos (unit_weight_pos u) (Real.exp_pos _)) (Λ_pos a b)

theorem unitLaw_sum (a b : ℕ) : ∑ u : UnitOf a b, unitLaw u = 1 := by
  simp only [unitLaw]
  rw [← sum_div]
  exact div_self (Λ_pos a b).ne'

/-- 𝔲 and 𝔲̄ have the same law. -/
theorem unitLaw_bar (u : UnitOf a b) : unitLaw (UnitOf.bar u) = unitLaw u := by
  simp only [unitLaw,bar_bar,add_comm (UnitOf.credit (UnitOf.bar u))]
  rfl

/-! ### Bundles -/

/-- A bundle of m units in skew order. -/
abbrev Bundle (a b m : ℕ) := Fin m → UnitOf a b

/-- q(𝔵), the product of the weights q(𝔲ᵢ). -/
def bundleWeight (x : Bundle a b m) : ℝ := ∏ i, UnitOf.q (x i)

/-- ℙ(𝔵) for independent units with the law ℙ. -/
def bundleLaw (x : Bundle a b m) : ℝ := ∏ i, unitLaw (x i)

/-- ℓ(𝔵) = ∑ ℓ(𝔲ᵢ), the sum of the credits of the forward list. -/
def bundleCredit (x : Bundle a b m) : ℝ := ∑ i, UnitOf.credit (x i)

/-- ∑ ℓ(𝔲̄ᵢ), the sum of the credits of the backward list. -/
def backCredit (x : Bundle a b m) : ℝ := ∑ i, UnitOf.credit (UnitOf.bar (x i))

theorem bundleWeight_pos (x : Bundle a b m) : 0 < bundleWeight x :=
  prod_pos fun _ _ ↦ unit_weight_pos _

theorem bundleLaw_pos (x : Bundle a b m) : 0 < bundleLaw x :=
  prod_pos fun _ _ ↦ unitLaw_pos _

theorem bundleLaw_sum (a b m : ℕ) : ∑ x : Bundle a b m, bundleLaw x = 1 := by
  have e := prod_univ_sum (fun _ : Fin m ↦ (univ : Finset (UnitOf a b))) (fun _ u ↦ unitLaw u)
  rw [Fintype.piFinset_univ] at e
  simp only [bundleLaw]
  rw [← e]
  exact prod_eq_one fun _ _ ↦ unitLaw_sum a b

/-- (36), (eq:credits): q(𝔶) e^{∑ ℓ(𝔲̄ᵢ)} = ℙ(𝔶) e^{m log Λ − ℓ(𝔶)}, where the 𝔲ᵢ are the units of 𝔶. Here Λ > 0, so the
logarithm is meaningful. -/
theorem eq_credits (y : Bundle a b m) :
    0 < Λ a b ∧ bundleWeight y * Real.exp (∑ i, UnitOf.credit (UnitOf.bar (y i))) =
      bundleLaw y * Real.exp (m * Real.log (Λ a b) - bundleCredit y) := by
  have pos := Λ_pos a b
  refine ⟨pos,?_⟩
  have law : bundleLaw y = bundleWeight y *
      (Real.exp (bundleCredit y) * Real.exp (∑ i, UnitOf.credit (UnitOf.bar (y i)))) / Λ a b ^ m := by
    simp only [bundleLaw,unitLaw,bundleWeight,bundleCredit]
    rw [prod_div_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_sum,
      sum_add_distrib,Real.exp_add]
  have power : Λ a b ^ m ≠ 0 := (pow_pos pos m).ne'
  have credit := (Real.exp_pos (bundleCredit y)).ne'
  rw [law,Real.exp_sub,Real.exp_nat_mul,Real.exp_log pos]
  field_simp

/-! ### The two lists of a bundle -/

/-- The forward list U₁, T₂*, U₃, T₄*, …, T₂ₘ* of a bundle. -/
def forward (x : Bundle a b m) : List Forest :=
  (List.ofFn x).flatMap fun u ↦ [DominoOf.U u.1,(DominoOf.T u.2).mirror]

/-- The backward list U₂ₘ, T₂ₘ₋₁*, U₂ₘ₋₂, …, T₁* of a bundle. -/
def backward (x : Bundle a b m) : List Forest :=
  (List.ofFn x).reverse.flatMap fun u ↦ [DominoOf.U u.2,(DominoOf.T u.1).mirror]

/-- The bundle 𝔲̄ₘ, …, 𝔲̄₁. -/
def turned : Bundle a b m ≃ Bundle a b m where
  toFun x i := UnitOf.bar (x i.rev)
  invFun x i := UnitOf.bar (x i.rev)
  left_inv x := funext fun i ↦ by simp only [Fin.rev_rev,bar_bar]
  right_inv x := funext fun i ↦ by simp only [Fin.rev_rev,bar_bar]

private theorem reverse_units (x : Bundle a b m) :
    List.ofFn (turned x) = (List.ofFn x).reverse.map UnitOf.bar := by
  apply List.ext_getElem
  · simp
  intro i h _
  rw [List.length_ofFn] at h
  simp only [List.getElem_ofFn,List.getElem_map,List.getElem_reverse,List.length_ofFn]
  refine congrArg (fun k ↦ UnitOf.bar (x k)) (Fin.ext ?_)
  simp only [Fin.val_rev]
  omega

/-- The backward list of a bundle is the forward list of the bundle 𝔲̄ₘ, …, 𝔲̄₁. -/
theorem backward_eq (x : Bundle a b m) : backward x = forward (turned x) := by
  rw [backward,forward,reverse_units,List.flatMap_map]
  rfl

theorem bundleLaw_turned (x : Bundle a b m) : bundleLaw (turned x) = bundleLaw x := by
  have e (i : Fin m) : unitLaw (turned x i) = unitLaw (x (Fin.revPerm i)) := unitLaw_bar _
  simp only [bundleLaw,e]
  exact Equiv.prod_comp Fin.revPerm (fun i ↦ unitLaw (x i))

/-- The two lists have the same law if the units are independent with the law ℙ. -/
theorem lists_same_law (G : List Forest → ℝ) :
    ∑ x : Bundle a b m, bundleLaw x * G (backward x) = ∑ x : Bundle a b m, bundleLaw x * G (forward x) := by
  rw [← Equiv.sum_comp turned (fun x : Bundle a b m ↦ bundleLaw x * G (forward x))]
  exact sum_congr rfl fun x _ ↦ by rw [bundleLaw_turned,backward_eq]

theorem forward_credit (x : Bundle a b m) : ((forward x).map credit).sum = bundleCredit x := by
  have e (l : List (UnitOf a b)) :
      ((l.flatMap fun u ↦ [DominoOf.U u.1,(DominoOf.T u.2).mirror]).map credit).sum =
        (l.map UnitOf.credit).sum := by
    induction l with
    | nil => rfl
    | cons u l ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero]
      rfl
  rw [forward,e,List.map_ofFn,List.sum_ofFn]
  rfl

theorem backward_credit (x : Bundle a b m) : ((backward x).map credit).sum = backCredit x := by
  rw [backward_eq,forward_credit]
  exact Equiv.sum_comp Fin.revPerm (fun i ↦ UnitOf.credit (UnitOf.bar (x i)))

/-- info: 'PaperLower.eq_credits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_credits
/-- info: 'PaperLower.lists_same_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lists_same_law
/-- info: 'PaperLower.backward_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms backward_credit

end
end PaperLower
