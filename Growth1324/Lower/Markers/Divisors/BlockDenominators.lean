module

public import Growth1324.Lower.Analytic.Crossing.SiteTest

/-! # Scalar identities for the three block denominators -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights Real
noncomputable section

variable {t : ℝ}

def lastEmpty (t : ℝ) :=
  chosen.j + chosen.e*chosen.y*t + (chosen.h*chosen.c*chosen.y + chosen.b*chosen.d)*t^2

def wholeEmpty (t : ℝ) := chosen.a + (chosen.i*chosen.y+chosen.o)*t

theorem last_empty (s t : ℝ) : (lastSix s t).empty = lastEmpty t := by
  simp only [lastSix, Six.scale, Six.plus, unitSix, leafSix, twigSix, twoSix, oneSix,
    pureSix, restore, Six.withStart, Six.cat, lastEmpty]
  ring

theorem whole_empty (s t : ℝ) : (wholeSix s t).empty = wholeEmpty t := by
  simp only [wholeSix, Six.scale, Six.plus, unitSix, leafSix, oneSix,
    pureSix, restore, Six.cat, wholeEmpty]
  ring

theorem fullQ_empty (s t b : ℝ) : (fullQ (s,t,b)).empty =
    chosen.x*u t + 1 - chosen.x + t*(u t*lastEmpty t + wholeEmpty t) := by
  simp only [fullQ, fullA, restore, fullW, completeW, Six.cat, Six.scale, Six.plus,
    Six.withStart, last_empty, whole_empty]
  ring

theorem pk_eq (ht : 0 < t) (hu : t ≤ 1/5) :
    1 + p t * k t = chosen.U t * v t := by
  unfold p k
  linear_combination quadratic ht.le hu

theorem k_pos_small (ht : 0 < t) (hu : t ≤ 1/5) : 0 < k t :=
  mul_pos (mul_pos ht (bounds ht.le hu).2.1) (v_bounds ht.le hu).1

theorem k_two_p (ht : 0 < t) (hu : t ≤ 1/5) : k t * (1 + 2*p t) < 1 := by
  obtain ⟨hU,_,hL⟩ := bounds ht.le hu
  have ub : chosen.U t ≤ 1 := by
    unfold U
    apply sub_le_self
    norm_num [chosen,y]
    positivity
  have tl : t * chosen.L t ≤ 1/5 := (mul_le_of_le_one_right ht.le hL).trans hu
  have hsq : 4*t^2*chosen.x*chosen.L t ≤ 4*(1/25)*chosen.x := by
    apply (mul_le_of_le_one_right (mul_nonneg (by positivity) x_pos.le) hL).trans
    exact mul_le_mul_of_nonneg_right (by nlinarith) x_pos.le
  have root : 7/15 < √(disc t) := by
    apply (Real.lt_sqrt (by norm_num)).2
    have hx : chosen.x = 7265/10000 := rfl
    unfold disc
    nlinarith
  have e : k t + 2 * chosen.U t * v t < 3 := by
    rw [k, ← add_mul, v, ← mul_div_assoc]
    exact (div_lt_iff₀ (by linarith : 0 < chosen.U t + √(disc t))).2 (by linarith)
  linarith only [e, pk_eq ht hu]

theorem last_identity (t : ℝ) :
    t * (chosen.x + t*lastEmpty t) = t*chosen.x*(t*chosen.x + t*chosen.L t + chosen.U t) := by
  unfold lastEmpty L U ell m
  have hx := x_pos.ne'
  field_simp
  ring

theorem last_scaled (ht : 0 < t) (hu : t ≤ 1/5) :
    t * (chosen.x + t*lastEmpty t) * v t ^ 2 = p t * (1+k t) * (1+p t) := by
  rw [last_identity]
  have h := pk_eq ht hu
  unfold p k at h ⊢
  linear_combination - (t*chosen.x*v t) * h
/-- For `0 < t ≤ 1/5`, the empty-coordinate denominator of `fullQ` equals `(1+p t)/v t` independently of marker and free value. -/
theorem one_sub_tE (s b : ℝ) (ht : 0 < t) (hu : t ≤ 1/5) :
    1 - t * (fullQ (s,t,b)).empty = (1+p t)/v t := by
  have hv := (v_bounds ht.le hu).1
  have hp := (p_bounds ht hu).1
  have c : (1-t*(1-chosen.x)-t^2*wholeEmpty t)*v t = 1+p t*k t+2*p t := by
    rw [pk_eq ht hu]
    unfold U wholeEmpty p
    ring
  rw [fullQ_empty, u]
  field_simp
  linear_combination (1+p t)*c - last_scaled ht hu

end
end Domino.Motif.Eight
