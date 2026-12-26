module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Entropy chord on the asymmetric class range

For the normalized entropy, introduce the partial path from the product law
to the final density. The derivative along this path is an affine numerator
divided by a positive affine denominator. Compare the derivatives directly,
including the zero-product limit.
-/
@[expose] public section
namespace Domino.Transport
open Real Set
noncomputable section

/-- The value at zero is the continuous extension. -/
def path (z t : ℝ) :=
  if z = 0 then t-t^2/2 else ((1+z)*log (1+t*z) - t*z)/z^2

def slope (z t : ℝ) := (1-t)/(1+t*z)

/-- Entropy after removing the linear term and the square of the class product. -/
def kernel (c u w : ℝ) := c^2 * path (c*u*w) 1

theorem cost (c u w : ℝ) :
    (1+c*u*w)*log (1+c*u*w) = c*u*w + u^2*w^2 * kernel c u w := by
  rw [kernel,← mul_assoc,show u^2*w^2*c^2 = (c*u*w)^2 by ring,path,one_mul]
  split
  · rename_i h
    simp [h]
  rename_i h
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 h)]
  ring

private theorem positive {z t : ℝ} (hz : -1 < z) (ht : t ∈ Icc (0:ℝ) 1) : 0 < 1+t*z := by
  rcases ht.1.eq_or_lt with h|h
  · simp [← h]
  linarith [ht.2,mul_lt_mul_of_pos_left hz h]

theorem derivative {z t : ℝ} (hz : -1 < z) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (path z) (slope z t) t := by
  have idt := hasDerivAt_id' t
  by_cases h : z = 0
  · subst z
    convert idt.sub ((idt.pow 2).div_const 2) using 1
    · funext u; simp [path]
    norm_num [slope]
  have den := positive hz ht
  have hz' := idt.mul_const z
  have logd := (hz'.const_add 1).log den.ne'
  convert (((logd.const_mul (1+z)).sub hz').div_const (z^2)) using 1
  · funext u; simp [path,h]
  unfold slope
  field_simp
  ring

private theorem reciprocal {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sum : a+b = 1) (hx : 0 < x) (hy : 0 < y) :
    1 / (a*x+b*y) ≤ a/x+b/y := by
  have hp : 0 < a*x+b*y := by
    rcases ha.eq_or_lt with e|e
    · rw [← e,zero_mul,zero_add,show b = 1 by linarith,one_mul]
      exact hy
    exact add_pos_of_pos_of_nonneg (mul_pos e hx) (mul_nonneg hb hy.le)
  field_simp
  have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))
  rw [show b = 1-a by linarith] at h ⊢
  linarith only [h]

private theorem slope_chord {a b x y t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sum : a+b = 1) (hx : -1 < x) (hy : -1 < y) (ht : t ∈ Icc (0:ℝ) 1) :
    slope (a*x+b*y) t ≤ a*slope x t + b*slope y t := by
  have h := mul_le_mul_of_nonneg_left
    (reciprocal ha hb sum (positive hx ht) (positive hy ht)) (sub_nonneg.mpr ht.2)
  rw [show a*(1+t*x)+b*(1+t*y) = 1+t*(a*x+b*y) by linarith only [sum]] at h
  unfold slope
  convert h using 1 <;> ring

private theorem chord {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (sum : a+b = 1) (hx : -1 < x) (hy : -1 < y) :
    path (a*x+b*y) 1 ≤ a*path x 1 + b*path y 1 := by
  let f := fun t ↦ a*path x t + b*path y t - path (a*x+b*y) t
  let g := fun t ↦ a*slope x t + b*slope y t - slope (a*x+b*y) t
  have hz : -1 < a*x+b*y := by
    rcases ha.eq_or_lt with e|e
    · rw [← e,zero_mul,zero_add,show b = 1 by linarith,one_mul]
      exact hy
    linarith [mul_lt_mul_of_pos_left hx e,mul_le_mul_of_nonneg_left hy.le hb]
  have deriv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (g t) t :=
    (((derivative hx ht).const_mul a).add
      ((derivative hy ht).const_mul b)).sub (derivative hz ht)
  have inc : MonotoneOn f (Icc (0:ℝ) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht ↦ (deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun _ ht ↦ sub_nonneg.mpr (slope_chord ha hb sum hx hy (interior_subset ht)))
  have eq (z : ℝ) : path z 0 = 0 := by simp [path]
  have h := inc (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [f,eq,mul_zero,add_zero,sub_zero] at h
  exact sub_nonneg.mp h

/-- The asymmetric endpoint bound, using the exact weights of the checker
when w is a multiple of 1/32. -/
theorem entropy_chord {c u w : ℝ} (hc : 0 ≤ c) (hc' : c < 16/15)
    (hu : -(3/4) ≤ u ∧ u ≤ 5/4) (hw : -(3/4) ≤ w ∧ w ≤ 5/4) :
    kernel c u w ≤ (5/4-w)/2 * kernel c u (-(3/4)) + (w+3/4)/2 * kernel c u (5/4) := by
  have lo : -1 < c*u*(-(3/4)) := by
    linarith only [hc',mul_le_mul_of_nonneg_left hu.2 hc]
  have hi : -1 < c*u*(5/4) := by
    linarith only [hc',mul_le_mul_of_nonneg_left hu.1 hc]
  have h := chord (a := (5/4-w)/2) (b := (w+3/4)/2)
    (by linarith [hw.2]) (by linarith [hw.1]) (by ring) lo hi
  rw [show (5/4-w)/2*(c*u*(-(3/4))) + (w+3/4)/2*(c*u*(5/4)) = c*u*w by ring] at h
  unfold kernel
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg c)).trans_eq (by ring)

/-- The chord using approximate upper endpoints, as an affine function of w. -/
theorem affine {c u w L H : ℝ} (hc : 0 ≤ c) (hc' : c < 16/15)
    (hu : -(3/4) ≤ u ∧ u ≤ 5/4) (hw : -(3/4) ≤ w ∧ w ≤ 5/4)
    (l : kernel c u (-(3/4)) ≤ L) (h : kernel c u (5/4) ≤ H) :
    kernel c u w ≤ (5*L+3*H)/8 + (H-L)/2*w := by
  refine (entropy_chord hc hc' hu hw).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left l (show 0 ≤ (5/4-w)/2 by linarith [hw.2]))
    (mul_le_mul_of_nonneg_left h (show 0 ≤ (w+3/4)/2 by linarith [hw.1]))).trans_eq ?_
  ring

end
end Domino.Transport
