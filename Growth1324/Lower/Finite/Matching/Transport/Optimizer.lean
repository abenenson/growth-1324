module

public import Growth1324.Lower.Finite.Matching.Transport.FinitePopulation
public import Mathlib.Topology.Order.IntermediateValue

/-! # Clipped maximizer for the asymmetric quartic

An exact remainder identity proves strong convexity and the rounding
bound. The response and its dual are controlled even at clipping.
-/
@[expose] public section
namespace Domino.Transport
open Set
noncomputable section

def box : Set ℝ := Icc (-(3/4)) (5/4)
def scores : Set ℝ := Icc (-(7/10)) (13/4)
def derivP (u : ℝ) := 7776/10000*u - 78/1000*u^2 + 5/100*u^3

def remainder (u v : ℝ) :=
  36852/100000 + ((u+v-104/100)^2+2*(u-52/100)^2)/80

def Optimal (y u : ℝ) : Prop := u ∈ box ∧ ∀ v ∈ box, (y-derivP u)*(v-u) ≤ 0

theorem correction (u v : ℝ) :
    penalty v = penalty u + derivP u * (v-u) + remainder u v * (v-u)^2 := by
  unfold penalty coeff derivP remainder
  ring

theorem both {u v : ℝ} (hu : u ∈ box) (hv : v ∈ box) :
    368/1000 ≤ remainder u v ∧ remainder u v ≤ 49/100 := by
  have bound (a : ℝ) (ha : a ∈ box) : (a-52/100)^2 ≤ (127/100:ℝ)^2 := by
    rw [sq_le_sq,abs_of_pos (by norm_num : (0:ℝ) < 127/100),abs_le]
    constructor <;> linarith only [ha.1,ha.2]
  unfold remainder
  constructor
  · linarith only [sq_nonneg (u+v-104/100),sq_nonneg (u-52/100)]
  · linarith only [bound u hu,bound v hv,sq_nonneg (u-v)]

theorem solve (y : ℝ) : ∃ u, Optimal y u := by
  have ord : -(3/4:ℝ) ≤ 5/4 := by norm_num
  rcases le_total y (derivP (-(3/4))) with h|h
  · exact ⟨_,⟨le_rfl,ord⟩,fun _ hv ↦
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hv.1)⟩
  rcases le_total (derivP (5/4)) y with k|k
  · exact ⟨_,⟨ord,le_rfl⟩,fun _ hv ↦
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k) (sub_nonpos.mpr hv.2)⟩
  have cont : Continuous derivP := by unfold derivP; fun_prop
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc ord cont.continuousOn (show y ∈ _ from ⟨h,k⟩)
  exact ⟨u,hu,fun _ _ ↦ by rw [e,sub_self,zero_mul]⟩

def response (y : ℝ) := (solve y).choose
def H (y : ℝ) := y*response y - penalty (response y)

theorem optimal (y : ℝ) : Optimal y (response y) := (solve y).choose_spec

theorem strong {y u v : ℝ} (hu : Optimal y u) (hv : v ∈ box) :
    y*v - penalty v + 368/1000*(v-u)^2 ≤ y*u - penalty u := by
  rw [correction u v]
  linarith only [hu.2 v hv,mul_le_mul_of_nonneg_right (both hu.1 hv).1 (sq_nonneg (v-u))]

theorem maximum (y : ℝ) {v : ℝ} (hv : v ∈ box) : y*v - penalty v ≤ H y := by
  unfold H
  linarith only [strong (optimal y) hv,sq_nonneg (v-response y)]

theorem mono_estimate {x y u v : ℝ} (hu : Optimal x u) (hv : Optimal y v) :
    736/1000*(u-v)^2 ≤ (x-y)*(u-v) := by
  linarith only [strong hu hv.1,strong hv hu.1]

theorem unique {y u : ℝ} (hu : Optimal y u) : response y = u := by
  have e := mono_estimate (optimal y) hu
  rw [sub_self,zero_mul] at e
  by_contra h
  linarith only [e,sq_pos_of_ne_zero (sub_ne_zero.mpr h)]

theorem response_zero : response 0 = 0 := by
  exact unique ⟨by norm_num [box],fun v _ ↦ by norm_num [derivP]⟩

theorem monotone : Monotone response := by
  intro x y h
  by_contra! e
  have pp := sq_pos_of_ne_zero (sub_ne_zero.mpr e.ne')
  have nn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr e.le)
  linarith only [pp,nn,mono_estimate (optimal x) (optimal y)]

theorem response_bound (x y : ℝ) :
    |response x-response y| ≤ (1000/736)*|x-y| := by
  rcases eq_or_ne (response x) (response y) with e|e
  · rw [e,sub_self,abs_zero]
    positivity
  have pp := abs_pos.mpr (sub_ne_zero.mpr e)
  have h := (mono_estimate (optimal x) (optimal y)).trans (le_abs_self _)
  rw [abs_mul,← sq_abs] at h
  apply le_of_mul_le_mul_left _ pp
  linarith only [h]

theorem continuous_response : Continuous response := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  refine ⟨ε*736/1000,by positivity,fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  linarith only [response_bound y x,hy]

theorem continuous_H : Continuous H := by
  have h := continuous_response
  unfold H penalty coeff
  fun_prop

/-- Upper Taylor bound on the dual, also across a clip point. -/
theorem smooth (y d : ℝ) :
    H (y+d) ≤ H y + d*response y + 1000/1472*d^2 := by
  have h := strong (optimal y) (optimal (y+d)).1
  unfold H
  linarith only [h,sq_nonneg (736/1000*(response (y+d)-response y) - d)]

theorem ratio_point {y : ℝ} (h : |y| ≤ 79/20) :
    0 ≤ y*response y ∧ y*response y ≤ 527/100*(response y)^2 := by
  have hn : 0 ≤ y * response y := by
    have a := mono_estimate (optimal y) (optimal 0)
    rw [response_zero,sub_zero,sub_zero] at a
    linarith only [a,sq_nonneg (response y)]
  refine ⟨hn,?_⟩
  rcases lt_or_ge |response y| (3/4) with lt|ge
  · obtain ⟨hl,hr⟩ := abs_lt.mp lt
    have hc : y = derivP (response y) := by
      have a := (optimal y).2 (-(3/4)) (by norm_num [box])
      have b := (optimal y).2 (5/4) (by norm_num [box])
      rcases lt_trichotomy y (derivP (response y)) with t|t|t
      · exact (not_lt.mpr a (mul_pos_of_neg_of_neg (sub_neg.mpr t) (sub_neg.mpr hl))).elim
      · exact t
      · exact (not_lt.mpr b (mul_pos (sub_pos.mpr t) (sub_pos.mpr (by linarith)))).elim
    have b : (response y)^2 ≤ (3/4:ℝ)^2 := by
      rw [sq_le_sq,abs_of_pos (by norm_num : (0:ℝ) < 3/4)]
      exact lt.le
    have a : 7776/10000 - 78/1000*response y + 5/100*(response y)^2 ≤ 527/100 := by
      linarith
    calc
      _ = derivP (response y) * response y := congrArg (· * response y) hc
      _ ≤ _ := by
        unfold derivP
        linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (response y))]
  · refine (le_abs_self _).trans ?_
    rw [abs_mul,← sq_abs,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end
end Domino.Transport
