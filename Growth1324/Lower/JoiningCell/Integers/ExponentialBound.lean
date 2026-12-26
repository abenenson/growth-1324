module

public import Growth1324.Lower.JoiningCell.Integers.ScoreTest
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Soundness of the fixed point exponential majorant

Use Mathlib's Taylor sums with a variable terminal coefficient. At each
Horner step round up for an upper bound and down before reciprocation.
-/
@[expose] public section
namespace Domino.Checker
noncomputable section
open Real

private theorem ceil_le (a b : ℕ) (hb : 0 < b) :
    (a:ℝ) / b ≤ ceilDiv a b := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < b)).mpr
  have h : a+b-1 < (ceilDiv a b + 1)*b :=
    (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  rw [Nat.add_mul, one_mul] at h
  exact_mod_cast (show a ≤ ceilDiv a b * b by omega)

private theorem pos : (0:ℝ) < scale := by norm_num [scale]

private def arg (base v : ℕ) : ℝ := (v:ℝ) / base

private theorem near_mono (base v n : ℕ) {a b : ℝ} (h : a ≤ b) :
    expNear n (arg base v) a ≤ expNear n (arg base v) b := by
  have hv : 0 ≤ arg base v := by unfold arg; positivity
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ arg base v ^ n / (n.factorial:ℝ))) _

private theorem step (unit : ℕ) (hu : 0 < unit) (base v k y : ℕ) (hb : 0 < base) :
    1 + arg base v / ((k:ℝ)+1) * ((y:ℝ)/unit) =
    (unit + (↑(y*v:ℕ) : ℝ) / ↑((k+1)*base:ℕ)) / unit := by
  unfold arg
  push_cast
  have hs : 0 < (unit:ℝ) := by positivity
  field_simp


private theorem up (unit : ℕ) (hu : 0 < unit) (base : ℕ) (hb : 0 < base) (v n y : ℕ) :
    expNear n (arg base v) ((y:ℝ)/unit) ≤ (hornerBase unit base true v n y : ℝ)/unit := by
  induction n generalizing y with
  | zero => simp [hornerBase]
  | succ k ih =>
    rw [expNear_succ, step unit hu _ _ _ _ hb, hornerBase]
    refine le_trans ?_ (ih (unit + ceilDiv (y*v) ((k+1)*base)))
    apply near_mono
    rw [Nat.cast_add]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact add_le_add_right (ceil_le _ _ (by positivity)) _

private theorem down (unit : ℕ) (hu : 0 < unit) (base : ℕ) (hb : 0 < base) (v n y : ℕ) :
    (hornerBase unit base false v n y : ℝ)/unit ≤ expNear n (arg base v) ((y:ℝ)/unit) := by
  induction n generalizing y with
  | zero => simp [hornerBase]
  | succ k ih =>
    rw [expNear_succ, step unit hu _ _ _ _ hb, hornerBase]
    refine le_trans (ih (unit + y*v/((k+1)*base))) ?_
    apply near_mono
    rw [Nat.cast_add]
    exact div_le_div_of_nonneg_right (add_le_add_right Nat.cast_div_le _) (Nat.cast_nonneg _)

private theorem raise (unit : ℕ) (hu : 0 < unit) (n y : ℕ) {x : ℝ} (h : exp x ≤ (y:ℝ)/unit) :
    exp (x * 2^n) ≤ (squareBase unit n y : ℝ)/unit := by
  induction n generalizing x y with
  | zero => simpa [squareBase]
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, squareBase]
    apply ih
    rw [mul_two, exp_add]
    refine (mul_self_le_mul_self (exp_pos x).le h).trans ?_
    rw [show ((y:ℝ)/unit)*((y:ℝ)/unit) = ((↑(y*y:ℕ):ℝ)/unit)/unit by
      push_cast; ring]
    exact div_le_div_of_nonneg_right (ceil_le _ unit hu) (Nat.cast_nonneg _)

private theorem high (u b : ℕ) (hu : 0 < u) (hb : 0 < b) (v : ℕ) (hv : v ≤ b) :
    exp (arg b v) ≤ (hornerBase u b true v 13 (u+u) : ℝ)/u := by
  have hu' : (0:ℝ) < u := by positivity
  have hv' : 0 ≤ arg b v := by unfold arg; positivity
  have hv₁ : arg b v ≤ 1 := (div_le_one (by positivity : (0:ℝ) < b)).mpr (by exact_mod_cast hv)
  refine (exp_bound' hv' hv₁ (n := 13) (by decide)).trans (le_trans ?_ (up u hu b hb v 13 _))
  unfold expNear
  rw [Nat.cast_add, ← two_mul, mul_div_cancel_right₀ _ hu'.ne']
  apply add_le_add_right
  have h : 0 ≤ arg b v ^ 13 / (Nat.factorial 13 : ℝ) := by positivity
  calc
    _ = arg b v ^ 13 / (Nat.factorial 13 : ℝ) * ((13+1:ℝ) / 13) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) h

private theorem low (u b : ℕ) (hu : 0 < u) (hb : 0 < b) (v : ℕ) :
    exp (-arg b v) ≤ (ceilDiv (u*u) (hornerBase u b false v 12 0) : ℝ)/u := by
  let y := hornerBase u b false v 12 0
  have hy : 0 < y := by
    have aux (k z : ℕ) : u ≤ hornerBase u b false v (k+1) z := by
      induction k generalizing z with
      | zero => rw [hornerBase, hornerBase]; omega
      | succ k ih => rw [hornerBase]; apply ih
    exact hu.trans_le (aux 11 0)
  have h : (y:ℝ)/u ≤ exp (arg b v) := by
    refine (down u hu b hb v 12 0).trans ?_
    simpa [expNear] using sum_le_exp_of_nonneg
      (show 0 ≤ arg b v by unfold arg; positivity) 12
  rw [exp_neg]
  refine (inv_anti₀ (by positivity) h).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (ceil_le (u*u) y hy) (Nat.cast_nonneg u))
  push_cast
  rw [inv_div]
  exact le_of_eq (by field_simp)

/-- The rounded integer exponential dominates the real one throughout
the checked range, including negative score products. -/
theorem expGrid_sound (x : ℤ) (hx : x.natAbs ≤ 320000000000000000) :
    exp ((x:ℝ) / scale) ≤ (expGrid x : ℝ) / scale := by
  have hs : 0 < scale := by decide
  have e : arg 640000000000000000 x.natAbs * 2^6 = |(x:ℝ)| / scale := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    unfold arg scale
    push_cast
    ring
  unfold expGrid
  split
  · rename_i hn
    rw [abs_of_neg (by exact_mod_cast hn : (x:ℝ) < 0), neg_div] at e
    have t := raise scale hs 6 _ (low scale 640000000000000000 hs (by decide) x.natAbs)
    rw [neg_mul, e, neg_neg] at t
    exact t
  · rename_i hn
    rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt hn : (0:ℝ) ≤ x)] at e
    rw [← e]
    exact raise scale hs 6 _ (high scale 640000000000000000 hs (by decide) x.natAbs
      (hx.trans (by decide)))

/-- The integer test implies the real-valued paired score inequality. -/
theorem pair_sound {a b : Mark} {lhs : ℕ} (h : pair a b lhs = true) :
    ((a.budget:ℝ)/scale) * ((b.budget:ℝ)/scale) *
      exp ((dot a b : ℝ)/scale) ≤ (lhs:ℝ)/scale := by
  simp only [pair, Bool.and_eq_true, rhs] at h
  have g : (a.budget:ℝ) * b.budget * expGrid (dot a b) ≤ (lhs:ℝ)*scale*scale := by
    exact_mod_cast (of_decide_eq_true h.2)
  refine (mul_le_mul_of_nonneg_left (expGrid_sound _ (of_decide_eq_true h.1)) (by positivity :
    0 ≤ ((a.budget:ℝ)/scale) * ((b.budget:ℝ)/scale))).trans ?_
  have hp := pos
  field_simp
  linarith only [g]

end
end Domino.Checker
