module

public import Growth1324.Lower.Markers.Divisors.DivisorOrder
public import Growth1324.Lower.Analytic.Crossing.RedRootBounds
public import Growth1324.Lower.Analytic.Turn.Graph.FirstCrossing

/-! # A rational lower pin for the red zero

One cubic sign test at `19/100` gives `19/100 < p t` for every size `t ≥ 177/1000` in the
range of the root lemmas. No radical is enclosed and no fine size cell is used. -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights Set
noncomputable section

variable {t r s : ℝ} {T Y : ℝ → ℝ} {w D : ℝ}

/-- A sign of `redDiv` at a marker `r ≤ 1` places `r` against the red zero. -/
theorem pin_of_red (ht : 0 ≤ t) (hu : t ≤ 1/5) (r0 : 0 < r) (r1 : r ≤ 1)
    (n : redDiv t r ≤ 0) : r ≤ p t := by
  have e : r*redDiv t r*v t = (r-p t)*(1-k t*r) := Domino.Motif.Eight.factor ht hu r0.ne'
  have a := mul_nonpos_of_nonpos_of_nonneg n (mul_pos r0 (v_bounds ht hu).1).le
  by_contra! b
  have q := mul_pos (sub_pos.mpr b) (k_bound ht hu r1)
  rw [← e] at q
  linarith only [q,a]

theorem pin_of_red_lt (ht : 0 ≤ t) (hu : t ≤ 1/5) (r0 : 0 < r) (r1 : r ≤ 1)
    (n : redDiv t r < 0) : r < p t := by
  have e : r*redDiv t r*v t = (r-p t)*(1-k t*r) := Domino.Motif.Eight.factor ht hu r0.ne'
  have a := mul_neg_of_neg_of_pos n (mul_pos r0 (v_bounds ht hu).1)
  by_contra! b
  have q := mul_nonneg (sub_nonneg.mpr b) (k_bound ht hu r1).le
  rw [← e] at q
  linarith only [q,a]

/-- Contrapositive of `pin_of_red` for a positive marker at most one. -/
theorem red_pos_of_right (ht : 0 ≤ t) (hu : t ≤ 1/5) (r0 : 0 < r) (r1 : r ≤ 1)
    (n : p t < r) : 0 < redDiv t r := by
  have e : r*redDiv t r*v t = (r-p t)*(1-k t*r) := Domino.Motif.Eight.factor ht hu r0.ne'
  by_contra! b
  have a := mul_nonpos_of_nonpos_of_nonneg b (mul_pos r0 (v_bounds ht hu).1).le
  have q := mul_pos (sub_pos.mpr n) (k_bound ht hu r1)
  rw [← e] at q
  linarith only [q,a]

/-- The test. After clearing the marker, `19/100*redDiv t (19/100)` is a cubic in `t` with
constant term `19/100` and three negative coefficients, so a lower bound on `t` suffices. -/
theorem left_test (lo : 177/1000 ≤ t) : redDiv t (19/100) < 0 := by
  have z : (0:ℝ) ≤ 177/1000 := by norm_num
  have a2 := pow_le_pow_left₀ z lo 2
  have a3 := pow_le_pow_left₀ z lo 3
  unfold redDiv
  apply Left.neg_of_mul_neg_right _ (by norm_num : (0:ℝ) ≤ 19/100)
  rw [denominator _ _ _ (by norm_num)]
  norm_num [U,L,m,ell,y,c,d,chosen]
  linarith only [lo,a2,a3]

/-- The rational lower pin. -/
theorem left_pin (lo : 177/1000 ≤ t) (hi : t ≤ 1/5) : 19/100 < p t :=
  pin_of_red_lt ((by norm_num : (0:ℝ) ≤ 177/1000).trans lo) hi (by norm_num) (by norm_num)
    (left_test lo)

/-- For `s > 0`, multiplying `chosen.cs s t` by `s/(chosen.x*(1+s))` recovers `t`, even at zero size. -/
theorem cs_unit (hs : 0 < s) (t : ℝ) : s/(chosen.x*(1+s))*chosen.cs s t = t := by
  have e : s*(1+1/s) = 1+s := by
    rw [mul_add,mul_one,mul_one_div_cancel hs.ne',add_comm]
  have q : 0 < 1+s := add_pos one_pos hs
  rw [div_mul_eq_mul_div,div_eq_iff (mul_pos x_pos q).ne']
  unfold Weights.cs
  linear_combination chosen.x*t*e

end

namespace Trajectory
open Station Set
noncomputable section

variable {f : ℝ → Point} {w D : ℝ}

theorem left_floor : 177/1000 ≤ tlo := by
  norm_num [tlo,Station.center]

/-- The first-crossing pin gives `left_margin` and hence the sign used by `Turn.betaV_box`. -/
theorem FirstCrossing.left_pin (h : FirstCrossing f w D) :
    19/100 < Eight.p (size8 f w) :=
  Eight.left_pin (left_floor.trans h.widePoint.1.2.1) h.turn.upper

/-- Independent route through the existing 25-digit bracket. It gives far more digits. -/
theorem FirstCrossing.sharp_pin (h : FirstCrossing f w D) :
    1949353744696070216258157/10^25 < Eight.p (size8 f w) ∧
      Eight.p (size8 f w) < 1949353744696070216258161/10^25 :=
  (red_bracket h.size.range).1

theorem FirstCrossing.left_mem (h : FirstCrossing f w D) : (19/100 : ℝ) ∈ Ioo 0 w :=
  ⟨by norm_num,h.left_pin.trans h.off.small⟩

/-- The sign needed at the lower slice, with its margin `size8 f w`. -/
theorem FirstCrossing.left_margin (h : FirstCrossing f w D) :
    siteDiv (some 0) (size8 f w) (19/100) ≤ -size8 f w :=
  h.turn.below_red h.off h.left_mem h.left_pin.le (some 0)

theorem FirstCrossing.left_sign (h : FirstCrossing f w D) :
    siteDiv (some 0) (size8 f w) (19/100) ≤ 0 :=
  h.left_margin.trans (neg_nonpos.mpr h.turn.size_pos.le)

end
end Trajectory
end Domino.Motif.Eight
