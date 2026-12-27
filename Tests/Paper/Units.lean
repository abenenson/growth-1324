import Tests.Paper.SecondHalfDefinitions

/-! # Units and the number Λ, Section 4.6

The credit of a forest from equation (34), the units with their weights and credits, and Λ as a sum
over all units. The theorem `Λ_eq` gives the second form of Λ on the page. Equations (23), (36) and
(38) use this Λ. -/
namespace PaperLower
open Domino Domino.Motif
open Finset
noncomputable section

/-- ℓ(F) = log(ρ⁺(F)/2), the credit of F, equation (34). -/
def credit (F : Forest) : ℝ := Real.log (rhoPlus F / 2)

theorem rhoPlus_pos (F : Forest) : 0 < rhoPlus F := by
  rw [rhoPlus_eq]
  exact prod_pos fun j hj ↦ rate_pos F (mem_Icc.mp hj).2

theorem exp_credit (F : Forest) : Real.exp (credit F) = rhoPlus F / 2 :=
  Real.exp_log (half_pos (rhoPlus_pos F))

instance (T U : Forest) : Fintype (Context.Layout T U) := Fintype.ofFinite _

/-- A domino of sizes (a,b): a forest T with a vertices, a forest U with b vertices, and an allowed
interleaving of the two. -/
abbrev DominoOf (a b : ℕ) := Σ p : ↥(level a ×ˢ level b), Context.Layout p.val.1 p.val.2

/-- A unit 𝔲 = (𝔡₁,𝔡₂), "Units" in Section 4.6. -/
abbrev UnitOf (a b : ℕ) := DominoOf a b × DominoOf a b

variable {a b : ℕ}

/-- The forest T of a domino. -/
def DominoOf.T (d : DominoOf a b) : Forest := d.1.val.1

/-- The forest U of a domino. -/
def DominoOf.U (d : DominoOf a b) : Forest := d.1.val.2

/-- The unit (𝔡₂,𝔡₁). -/
def UnitOf.bar (u : UnitOf a b) : UnitOf a b := (u.2,u.1)

/-- q(𝔲) = z^(2(a+b)). -/
def UnitOf.q (_ : UnitOf a b) : ℝ := z^(2*(a+b))

/-- ℓ(𝔲) = ℓ(U₁) + ℓ(T₂*), the credit of a unit. -/
def UnitOf.credit (u : UnitOf a b) : ℝ :=
  PaperLower.credit (DominoOf.U u.1) + PaperLower.credit (DominoOf.T u.2).mirror

/-- Λ = ∑ q(𝔲) e^(ℓ(𝔲)+ℓ(𝔲̄)) over all units of sizes (a,b), "Units" in Section 4.6. -/
def Λ (a b : ℕ) : ℝ :=
  ∑ u : UnitOf a b, UnitOf.q u * Real.exp (UnitOf.credit u + UnitOf.credit (UnitOf.bar u))

private def share (d : DominoOf a b) : ℝ :=
  rhoPlus (DominoOf.T d).mirror * rhoPlus (DominoOf.U d) / 4

private theorem unit_share (u : UnitOf a b) :
    Real.exp (UnitOf.credit u + UnitOf.credit (UnitOf.bar u)) = share u.1 * share u.2 := by
  change Real.exp ((credit (DominoOf.U u.1) + credit (DominoOf.T u.2).mirror) +
    (credit (DominoOf.U u.2) + credit (DominoOf.T u.1).mirror)) = _
  rw [Real.exp_add,Real.exp_add,Real.exp_add,exp_credit,exp_credit,exp_credit,exp_credit,share,share]
  ring

private theorem count (T U : Forest) :
    (Fintype.card (Context.Layout T U) : ℝ) = shuffles (T,U.mirror) := by
  rw [← Nat.card_eq_fintype_card]
  exact Eight.allCount_eq T U

private theorem share_sum (a b : ℕ) : ∑ d : DominoOf a b, share d =
    ∑ T ∈ level a, ∑ U ∈ level b, shuffles (T,U.mirror) * (rhoPlus T.mirror * rhoPlus U / 4) := by
  rw [Fintype.sum_sigma]
  refine (Eq.trans ?_ (sum_coe_sort (level a ×ˢ level b) (fun p : Forest × Forest ↦
    (shuffles (p.1,p.2.mirror) : ℝ) * (rhoPlus p.1.mirror * rhoPlus p.2 / 4)))).trans
      (sum_product _ _ _)
  refine sum_congr rfl fun p _ ↦ ?_
  change ∑ _x : Context.Layout p.val.1 p.val.2,
    rhoPlus p.val.1.mirror * rhoPlus p.val.2 / 4 = _
  rw [sum_const,card_univ,nsmul_eq_mul,count]

/-- **Λ = (M⁺_{a,b}/4)²**, "Units" in Section 4.6. -/
theorem Λ_eq (a b : ℕ) : Λ a b = (Mplus a b / 4)^2 := by
  have total : z^(a+b) * ∑ d : DominoOf a b, share d = Mplus a b / 4 := by
    rw [share_sum,Mplus,mul_div_assoc,sum_div]
    refine congrArg (z^(a+b) * ·) (sum_congr rfl fun T _ ↦ ?_)
    rw [sum_div]
    exact sum_congr rfl fun U _ ↦ by ring
  have square : Λ a b =
      z^(2*(a+b)) * ((∑ d : DominoOf a b, share d) * ∑ d : DominoOf a b, share d) := by
    rw [Λ,sum_mul_sum,mul_sum,Fintype.sum_prod_type]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun e _ ↦ congrArg (z^(2*(a+b)) * ·) (unit_share (d,e))
  rw [square,← total]
  ring

/-- If M⁺_{a,b} > 4 then Λ > 1, as the proof of Proposition 14 uses it. -/
theorem one_lt_Λ (h : 4 < Mplus a b) : 1 < Λ a b := by
  rw [Λ_eq]
  exact one_lt_pow₀ (by linarith) two_ne_zero

/-- info: 'PaperLower.Λ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Λ_eq
/-- info: 'PaperLower.one_lt_Λ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_lt_Λ

end
end PaperLower
