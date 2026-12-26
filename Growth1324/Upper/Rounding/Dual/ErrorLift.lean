import Growth1324.Upper.Rounding.Dual.ReserveValues
import Growth1324.Upper.Rounding.Dual.Residual

noncomputable section
namespace Folded
open Signed Signed.Gap.RealGap Finset

variable {I J D L : Type} [Fintype J] [Fintype D]

theorem length_sq (x : Vec J) : length x ^ 2 = energy x := by
  exact Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem length_add (x y : Vec J) :
    length (fun j => x j + y j) ≤ length x + length y := by
  have e : energy (fun j => x j + y j) = energy x + 2 * dot x y + energy y := by
    simp only [energy, dot, add_sq, mul_assoc, sum_add_distrib, mul_sum]
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [e, add_sq, length_sq, length_sq, mul_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (cs x y)
    (by norm_num : (0 : ℝ) ≤ 2))) le_rfl

/-- An error budget must cover the error in the whole output vector.
The slack test is one-sided before it is squared. -/
theorem transfer (X Y : Vec J) (ε s S : ℝ)
    (he : 0 ≤ ε) (hs : ε ≤ s) (hl : s ≤ S)
    (err : energy (fun j => X j - Y j) ≤ ε^2)
    (test : energy Y ≤ (s-ε)^2) : length X ≤ S := by
  have h := length_add (fun j => X j - Y j) Y
  simp only [sub_add_cancel] at h
  refine h.trans ((add_le_add (Real.sqrt_le_iff.mpr ⟨he,err⟩)
    (Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr hs,test⟩)).trans ?_)
  rwa [add_sub_cancel]

variable (d : Difference J) (H Z : Mat D J) (σ η : Vec J)
  (α : ℝ) (B : Kernel I) (P : Mat I J) (T : Mat J J) (V : Vec I)

def slack (i : I) := V i - (1-α) * token B V i

/-- The statement consumed by the block argument contains no projector. -/
def Lift : Prop := ∀ i x,
  dot (residual α B P T i) x ≤ gauge d H σ x * slack α B V i

section
variable [DecidableEq J]

theorem lift_norm (h : Guard σ η)
    (check : ∀ i, length (folded α B P T (W d H η Z) i) ≤ slack α B V i) :
    Lift d H σ α B P T V := by
  intro i x
  refine (dual_bound d H σ η Z h _ _).trans ?_
  rw [fold]
  exact mul_le_mul_of_nonneg_left (check i) (Real.sqrt_nonneg _)

theorem lift_premise (h : Guard σ η)
    (sign : ∀ i, 0 ≤ slack α B V i)
    (check : ∀ i, energy (folded α B P T (W d H η Z) i) ≤ slack α B V i ^ 2) :
    Lift d H σ α B P T V := by
  exact lift_norm d H Z σ η α B P T V h fun i => Real.sqrt_le_iff.mpr ⟨sign i,check i⟩

/-- Conditional numerical interface. All values must be expressed at a common scale. -/
theorem lift_rounded (h : Guard σ η)
    (Y : Mat I (D ⊕ J)) (ε s : Vec I)
    (positive : ∀ i, 0 < ε i) (sign : ∀ i, ε i ≤ s i)
    (lower : ∀ i, s i ≤ slack α B V i)
    (error : ∀ i, energy (fun k => folded α B P T (W d H η Z) i k - Y i k) ≤ ε i ^ 2)
    (test : ∀ i, energy (Y i) ≤ (s i - ε i)^2) :
    Lift d H σ α B P T V := by
  exact lift_norm d H Z σ η α B P T V h fun i =>
    transfer _ (Y i) (ε i) (s i) _ (positive i).le (sign i) (lower i) (error i) (test i)

end

variable [Fintype L]

def destination (F : Mat I L) (x : Vec J) (a : Vec L) : Vec I :=
  fun i => mv P x i + mv F a i

def candidate (R : Mat I L) (x : Vec J) (a : Vec L) (g : ℝ) : Vec I :=
  fun i => mv P (mv T x) i + g * V i + mv R a i

/-- F contains the additional input columns, R their separate supersolutions. -/
theorem block (p : Lift d H σ α B P T V) (hs : ∀ i, 0 ≤ slack α B V i)
    (F R : Mat I L) (x : Vec J) (a : Vec L) (g : ℝ)
    (hg : gauge d H σ x ≤ g) (ha : ∀ l, 0 ≤ a l)
    (hw : ∀ i l, α * F i l + (1-α) * token B (tr R l) i ≤ R i l)
    (i : I) :
    α * destination P F x a i + (1-α) * token B (candidate P T V R x a g) i ≤
      candidate P T V R x a g i := by
  have core := (p i x).trans (mul_le_mul_of_nonneg_right hg (hs i))
  rw [residual_action, slack] at core
  have extra : α * mv F a i + (1-α) * token B (mv R a) i ≤ mv R a i := by
    rw [token_linear]
    simp only [mv, dot, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right (hw i l) (ha l)
  have add : token B (candidate P T V R x a g) i =
      token B (mv P (mv T x)) i + g * token B V i + token B (mv R a) i := by
    have h₁ := row_add_mul (B i) (fun j => mv P (mv T x) j + g * V j) (mv R a) 1
    rw [row_add_mul (B i) (mv P (mv T x)) V g] at h₁
    simp only [one_mul] at h₁
    exact h₁
  rw [add, destination, candidate]
  linarith only [core, extra]

/-- The rational supersolution required in the local row field of the interface.
The stop and output identities bind the actual rows. Neither asserts an inequality. -/
theorem rational_block {β : ℚ} (p : Lift d H σ β B P T V)
    (hs : ∀ i, 0 ≤ slack β B V i)
    (F R : Mat I L) (x : Vec J) (a : Vec L) (g : ℝ)
    (hg : gauge d H σ x ≤ g) (ha : ∀ l, 0 ≤ a l)
    (hw : ∀ i l, (β : ℝ) * F i l + (1-(β : ℝ)) * token B (tr R l) i ≤ R i l)
    (stops y : Pay I) (hin : liftPay stops = destination P F x a)
    (hout : liftPay y = candidate P T V R x a g) : Signed.Super β B stops y := by
  intro i
  apply (Rat.cast_le (K := ℝ)).mp
  rw [castStep]
  change update β B (liftPay stops) (liftPay y) i ≤ liftPay y i
  rw [hin, hout]
  exact block d H σ β B P T V p hs F R x a g hg ha hw i

end Folded
