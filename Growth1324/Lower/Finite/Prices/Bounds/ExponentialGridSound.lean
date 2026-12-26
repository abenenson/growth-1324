module

public import Growth1324.Lower.Finite.Prices.Bounds.ExponentialGrid
public import Growth1324.Lower.JoiningCell.Integers.ExponentialBound
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Soundness of the interpolated exponential bound -/
@[expose] public section
namespace Domino.Checker.Chord
open Real
noncomputable section

private theorem point_ok (i : ℕ) (hi : i ≤ 4095) :
    exp ((knot i : ℝ) / scale) ≤ (point i : ℝ) / scale := by
  rw [point,fastGrid_eq]
  exact expGrid_sound _ (by unfold knot step shift; omega)

private theorem segment_ok (i t : ℕ) (hi : i < 4095) (ht : t ≤ step) :
    exp (((knot i : ℝ) + t) / scale) ≤ (segment i t : ℝ) / (scale * (step:ℝ)) := by
  have hstep : (0:ℝ) < step := by norm_num [step]
  have a : 0 ≤ ((step - t : ℕ):ℝ) / step := by positivity
  have b : 0 ≤ (t:ℝ) / step := by positivity
  have sum : ((step - t : ℕ):ℝ) / step + (t:ℝ) / step = 1 := by
    rw [← add_div,← Nat.cast_add,Nat.sub_add_cancel ht,div_self hstep.ne']
  have h := convexOn_exp.2 (Set.mem_univ ((knot i : ℝ) / scale))
    (Set.mem_univ ((knot i.succ : ℝ) / scale)) a b sum
  simp only [smul_eq_mul] at h
  have e : (knot i.succ : ℝ) = (knot i : ℝ) + step := by
    simp only [knot,Int.natCast_succ,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
      Int.cast_add,Int.cast_one]
    ring
  have w : ((step - t : ℕ):ℝ) / step * ((knot i : ℝ) / scale) +
      (t:ℝ) / step * ((knot i.succ : ℝ) / scale) = ((knot i : ℝ) + t) / scale := by
    rw [e,Nat.cast_sub ht]
    field_simp
    ring
  rw [w] at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left (point_ok i hi.le) a)
    (mul_le_mul_of_nonneg_left (point_ok i.succ hi) b)).trans_eq ?_)
  simp only [segment,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.cast_add,Nat.cast_mul]
  ring

theorem bound (x : ℤ) (lo : -shift ≤ x) (hi : index x < 4095) :
    exp ((x:ℝ) / scale) ≤ (value x : ℝ) / (scale * (step:ℝ)) := by
  have eq : value x = segment (index x) (rem x) := by
    unfold value
    cases index x <;> rfl
  have hd : knot (index x) + (rem x : ℤ) = x := by
    unfold knot index rem shift step at *
    omega
  have h := segment_ok (index x) (rem x) hi (Nat.mod_lt _ (by decide : 0 < step)).le
  rw [eq]
  rw [← Int.cast_natCast (R := ℝ) (rem x),← Int.cast_add,hd] at h
  exact h

theorem test_ok {a b : Mark} {v : ℕ} (h : test a b v = true) :
    ((a.budget:ℝ)/scale) * ((b.budget:ℝ)/scale) *
      exp ((dot a b : ℝ)/scale) ≤ (v:ℝ)/scale := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  have g : (a.budget:ℝ) * b.budget * value (dot a b) ≤ (v:ℝ)*scale*scale*step := by
    exact_mod_cast h.2
  have hs : (0:ℝ) < scale := by norm_num [scale]
  have ht : (0:ℝ) < step := by norm_num [step]
  refine (mul_le_mul_of_nonneg_left (bound _ h.1.1 h.1.2) (by positivity :
    0 ≤ ((a.budget:ℝ)/scale) * ((b.budget:ℝ)/scale))).trans ?_
  field_simp
  linarith only [g]
/-- Either successful branch of `check` bounds the product of the scaled budgets and the exponential by `v / scale`. -/
theorem check_ok {a b : Mark} {v : ℕ} (h : check a b v = true) :
    ((a.budget:ℝ)/scale) * ((b.budget:ℝ)/scale) *
      exp ((dot a b : ℝ)/scale) ≤ (v:ℝ)/scale := by
  rcases Bool.or_eq_true_iff.mp h with t|t
  · exact test_ok t
  exact pair_sound ((fastPair_eq _ _ _).symm ▸ t)

end
end Domino.Checker.Chord
