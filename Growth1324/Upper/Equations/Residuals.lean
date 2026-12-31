module

public import Growth1324.Upper.Equations.Descents
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Field.Basic

/-! # The residual test, and the backward step keeps the order

`ResidualTest`: if a linear map shrinks the largest absolute value by a factor below one, then one residual bounds the
distance to the solution. `BackMonotone`: a larger function has a larger backward value. The reason is that a descent from an unrestricted gap
never gains: `drop nil (gap Y) ≤ gap Y` for `Y ≥ 0`. -/

@[expose] public section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper

/-! ## The residual test -/

theorem residual_test : ResidualTest := by
  intro A ρ ε b x y hρ hA hx hy i
  let M := univ.sup' univ_nonempty fun j => |(y - x) j|
  have error : ∀ j, |(y - x) j| ≤ ε + ρ * M := by
    intro j
    have e : (y - x) j = (y j - (b j + A y j)) + A (y - x) j := by
      have := hx j
      simp only [map_sub, Pi.sub_apply]
      linear_combination -this
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (hy j) (hA (y - x) j))
  have top : M ≤ ε + ρ * M := sup'_le _ _ fun j _ => error j
  have bound : M ≤ ε / (1 - ρ) := by
    rw [le_div_iff₀ (sub_pos.2 hρ)]
    linarith
  exact (le_sup' (fun j => |(y - x) j|) (mem_univ i)).trans bound

/-! ## A gap is linear and positive -/

variable (R : Reader)

theorem token_sub (Y Z : Mask → ℝ) : token R (Y - Z) = token R Y - token R Z := by
  refine (eq_token R fun i => ?_).symm
  simp only [Pi.sub_apply]
  linear_combination token_eq R Y i - token_eq R Z i

theorem gap_sub (Y Z : Mask → ℝ) : gap R (Y - Z) = gap R Y - gap R Z := by
  ext i
  simp only [gap, token_sub, Pi.sub_apply]
  ring

theorem token_nonneg {Y : Mask → ℝ} (h : 0 ≤ Y) : 0 ≤ token R Y := by
  obtain ⟨m, hm⟩ := Finite.exists_min (token R Y)
  have q0 := R.q_pos m
  have q1 := R.close_pos m
  have s1 : 0 < 1 - R.s := sub_pos.2 R.s_lt
  have e := token_eq R Y m
  have open_le := mul_le_mul_of_nonneg_left (hm (up m)) q0.le
  have close_le := mul_le_mul_of_nonneg_left
    (add_le_add (mul_nonneg R.α_pos.le (h (down m))) (mul_le_mul_of_nonneg_left (hm (down m)) R.s_pos.le)) q1.le
  have low : 0 ≤ token R Y m := by
    by_contra neg
    have := mul_pos (mul_pos q1 s1) (neg_pos.2 (not_le.1 neg))
    nlinarith
  exact fun i => low.trans (hm i)

theorem gap_nonneg {Y : Mask → ℝ} (h : 0 ≤ Y) : 0 ≤ gap R Y := fun i =>
  add_nonneg (mul_nonneg R.α_pos.le (h i)) (mul_nonneg R.s_pos.le (token_nonneg R h i))

/-! ## A descent is linear and keeps the order -/

theorem drop_sub (F : Domino.Forest) (f g : Mask → ℝ) : drop R F (f - g) = drop R F f - drop R F g := by
  ext i
  simp only [drop, Pi.sub_apply]
  rw [← (summable_drop R F f i).tsum_sub (summable_drop R F g i)]
  exact tsum_congr fun k => mul_sub _ _ _

theorem drop_mono (F : Domino.Forest) {f g : Mask → ℝ} (h : f ≤ g) : drop R F f ≤ drop R F g := fun i =>
  (summable_drop R F f i).tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (h _) (H_nonneg R k F i))
    (summable_drop R F g i)

theorem drops_sub (j : ℕ) (f g : Mask → ℝ) :
    (drop R .nil)^[j] (f - g) = (drop R .nil)^[j] f - (drop R .nil)^[j] g := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', ih, drop_sub]

/-- The first `n` sizes of descent from an unrestricted gap are part of the gap that starts with a second-row vertex. -/
theorem partial_drop_le {Y : Mask → ℝ} (h : 0 ≤ Y) (n : ℕ) (i : Mask) :
    ∑ g ∈ range n, H R g .nil i * gap R Y (fall g i) ≤ R.s * token R Y i := by
  have sT : ∀ j, R.s * token R Y j ≤ gap R Y j := fun j =>
    le_add_of_nonneg_left (mul_nonneg R.α_pos.le (h j))
  induction n generalizing i with
  | zero => simpa using mul_nonneg R.s_pos.le (token_nonneg R h i)
  | succ n ih =>
    have later : ∑ g ∈ range n, H R (g + 1) .nil i * gap R Y (fall (g + 1) i) ≤
        R.q i * (R.s * token R Y (up i)) := by
      have expand : ∀ g, H R (g + 1) .nil i * gap R Y (fall (g + 1) i) = R.q i * ∑ a ∈ range (g + 1),
          H R a .nil (up i) * (H R (g - a) .nil (fall a (up i)) * gap R Y (fall (g - a) (fall a (up i)))) := by
        intro g
        rw [H_nil, D_succ, sum_cuts_nil, mul_assoc, sum_mul]
        congr 1
        refine sum_congr rfl fun a ha => ?_
        have := mem_range.1 ha
        rw [fall_fall, show a + (g - a) + 1 = g + 1 by omega, H_nil R a, mul_assoc]
      simp only [expand, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (R.q_pos i).le
      refine (triangle_le n (u := fun a b => H R a .nil (up i) *
        (H R b .nil (fall a (up i)) * gap R Y (fall b (fall a (up i))))) fun a b => ?_).trans ?_
      · exact mul_nonneg (H_nonneg R _ _ _) (mul_nonneg (H_nonneg R _ _ _) (gap_nonneg R h _))
      · refine le_trans (sum_le_sum fun a _ => ?_) (ih (up i))
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((ih _).trans (sT _)) (H_nonneg R _ _ _)
    rw [sum_range_succ', fall_zero, H_nil, D_zero_nil]
    have e := token_eq R Y i
    have g : gap R Y (down i) = R.α * Y (down i) + R.s * token R Y (down i) := rfl
    rw [← g] at e
    calc _ ≤ R.q i * (R.s * token R Y (up i)) + R.s * (1 - R.q i) * gap R Y (down i) := by gcongr
      _ = _ := by rw [e]; ring

theorem drop_gap_le {Y : Mask → ℝ} (h : 0 ≤ Y) : drop R .nil (gap R Y) ≤ gap R Y := fun i =>
  (Real.tsum_le_of_sum_range_le (fun g => mul_nonneg (H_nonneg R g _ i) (gap_nonneg R h _))
    fun n => partial_drop_le R h n i).trans (le_add_of_nonneg_left (mul_nonneg R.α_pos.le (h i)))

theorem drops_gap_le {Y : Mask → ℝ} (h : 0 ≤ Y) (j : ℕ) : (drop R .nil)^[j] (gap R Y) ≤ gap R Y := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (drop_mono R _ ih).trans (drop_gap_le R h)

/-! ## The backward step keeps the order -/

theorem back_monotone : BackMonotone := by
  intro R f g h i
  have nonneg : 0 ≤ g - f := fun i => sub_nonneg.2 (h i)
  have free := gap_nonneg R nonneg i
  refine sup'_le _ _ fun j hj => le_trans ?_ (le_sup' (fun j => if j = 0 then gap R g i else
    gap R g i - ((drop R .nil)^[j] (gap R g)) i) hj)
  have few := drops_gap_le R nonneg j i
  rw [gap_sub] at free few
  rw [drops_sub] at few
  simp only [Pi.sub_apply, Pi.zero_apply] at free few
  split <;> linarith

end Growth1324.Upper
