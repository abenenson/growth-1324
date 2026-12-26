import Growth1324.Upper.Rounding.Dual.ErrorLift
import Growth1324.Upper.Rounding.Dual.Routing

noncomputable section
namespace Folded
open Signed (Reserve Pay)
open Signed.Gap.RealGap

variable {n : ℕ} {K D L : Type} [Fintype K] [DecidableEq K] [Fintype D]
  (e : Contour.Site ≃ Fin n) (b : Scan.Bias) (β : ℚ) (Φ : Mat (Fin n) K)

theorem free_lift (T : Mat K K) (H Z : Mat D K) (σ η : Vec K)
    (V : Vec (Fin n)) (h : Guard σ η) (hs : ∀ i, 0 ≤ slack β (Scan.G e b) V i)
    (hc : ∀ i, energy (folded β (Scan.G e b) Φ T (W free H η Z) i) ≤
      slack β (Scan.G e b) V i ^ 2) :
    ∀ i x, dot (residual β (Scan.G e b) Φ T i) x ≤
      gauge free H σ x * slack β (Scan.G e b) V i := by
  exact lift_premise free H Z σ η β (Scan.G e b) Φ T V h hs hc

variable (T : Mat (Fin 8 × K) (Fin 8 × K)) (H Z : Mat D (Fin 8 × K))
    (σ η : Vec (Fin 8 × K)) (V : Vec (Reserve n))

theorem reserve_lift (h : Guard σ η) (hs : ∀ i, 0 ≤ slack β (Scan.B e b) V i)
    (hc : ∀ i, energy (folded β (Scan.B e b) (slots Φ) T (W (reserve 8 K) H η Z) i) ≤
      slack β (Scan.B e b) V i ^ 2) :
    Lift (reserve 8 K) H σ β (Scan.B e b) (slots Φ) T V := by
  exact lift_premise (reserve 8 K) H Z σ η β (Scan.B e b) (slots Φ) T V h hs hc

/-- A row client with all eight signed stop codes. The caller supplies the actual read
equalities for all slots and storage inequalities at the used entrances. No distinctness of z is needed. -/
theorem local_row [Fintype L] (h : Guard σ η)
    (hs : ∀ i, 0 ≤ slack β (Scan.B e b) V i)
    (hc : ∀ i, energy (folded β (Scan.B e b) (slots Φ) T (W (reserve 8 K) H η Z) i) ≤
      slack β (Scan.B e b) V i ^ 2)
    (F R : Mat (Reserve n) L) (x : Vec (Fin 8 × K)) (a : Vec L) (g : ℝ)
    (hg : gauge (reserve 8 K) H σ x ≤ g) (ha : ∀ l, 0 ≤ a l)
    (hw : ∀ i l, (β : ℝ) * F i l + (1-(β : ℝ)) * token (Scan.B e b) (tr R l) i ≤ R i l)
    (z : Fin 8 → ℤ) (read : ℤ → Fin n → ℚ) (y : Pay (Reserve n))
    (hin : ∀ r i, (read (z r) i : ℝ) = (∑ j, Φ i j * x (r,j)) + mv F a (r,i))
    (hout : liftPay y = candidate (slots Φ) T V R x a g)
    (used : ℕ → Prop) (out : ℕ → Fin n → ℚ)
    (store : ∀ r, used r → ∀ i, y (Floor.cap r,i) ≤ out r i) :
    ∃ Y : Reserve n → ℚ,
      Signed.Super β (Scan.B e b) (fun j => read (z j.1) j.2) Y ∧
      ∀ r, used r → ∀ i, Y (Floor.cap r,i) ≤ out r i := by
  refine ⟨y, ?_, store⟩
  have p := reserve_lift e b β Φ T H Z σ η V h hs hc
  refine rational_block (reserve 8 K) H σ (Scan.B e b) (slots Φ) T V p hs
    F R x a g hg ha hw _ y ?_ hout
  funext ⟨r,i⟩
  rw [destination, eval_slots]
  exact hin r i

/-- The numerator test uses the square of the common denominator. -/
theorem dyadic {J : Type} (a b : Vec J) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (h : ∀ j, (2:ℝ)^80 ≤ a j * b j) :
    Guard (fun j => a j / 2^40) (fun j => b j / 2^40) := by
  apply scaled_guard a b (by norm_num) ha hb
  rw [← pow_mul]
  exact h

theorem field_error {J : Type} [Fintype J] (X Y : Vec J) (δ ε : ℝ)
    (err : ∀ j, |X j - Y j| ≤ δ)
    (budget : (Fintype.card J : ℝ) * δ^2 ≤ ε^2) :
    energy (fun j => X j - Y j) ≤ ε^2 := by
  refine le_trans (b := ∑ _ : J, δ^2) ?_ (by simpa using budget)
  exact Finset.sum_le_sum fun j _ => sq_le_sq.mpr ((err j).trans (le_abs_self δ))

/-- Strict upper endpoints apply both before and after inserting offsets.
For t = 0 all three modes read the original signed lane. -/
theorem read_round {s n t mask offsets i : ℕ} {input bias b : ℤ}
    {x : Packed.Vec} {m : ℕ → Packed.Mode} (ht : t < s)
    (hx : input = Packed.pack s n x) (hb : bias = Packed.pack s n (fun _ => b))
    (ho : (offsets : ℤ) = Packed.pack s n (fun j => Packed.delta t (m j)))
    (hl : mask = Packed.low s n t)
    (h : Packed.Fits s n (fun j => x j + Packed.base t * b))
    (hadj : Packed.Fits s n (Packed.adjusted t b m x)) (hi : i < n) :
    Packed.valueAt s i b (Packed.roundInt t input bias offsets mask) =
      if t = 0 then x i else Packed.rd t (m i) (x i) := by
  rw [Packed.round_read ht hx hb ho hl h hadj hi]
  split
  · subst t
    exact Packed.zero_shift _ _
  · rfl

end Folded

