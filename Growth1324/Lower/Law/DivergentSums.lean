module

public import Growth1324.Lower.Staircase.Moves
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # An estimate for the critical sum method

At a stationary endpoint a positive marked derivative forces the damped sum to
diverge. `critical_divergence` states this with all its premises. The private
theorem `damp` is the bound for one term.
-/
@[expose] public section
namespace Domino
noncomputable section
open Finset Filter Topology

private theorem damp {δ q : ℝ} (hd : 0 < δ) (hq : 0 ≤ q) (hu : q ≤ 1) (n : ℕ) (x : ℝ) :
    (x - 2*δ*n) * (1-q^n) ≤ (1-q) * (Real.exp (x-δ*n) / δ) := by
  have h₁ : 1-q^n ≤ n * (1-q) := by
    linarith [one_add_mul_sub_le_pow (show -1 ≤ q by linarith) n]
  have h₂ : 0 ≤ 1-q^n := sub_nonneg.mpr (pow_le_one₀ hq hu)
  have h₃ : (n:ℝ) ≤ Real.exp (δ*n) / δ := by
    rw [le_div_iff₀ hd]
    linarith [Real.add_one_le_exp (δ*n)]
  calc
    _ ≤ Real.exp (x-2*δ*n) * (1-q^n) := by
      apply mul_le_mul_of_nonneg_right _ h₂
      linarith [Real.add_one_le_exp (x-2*δ*n)]
    _ ≤ Real.exp (x-2*δ*n) * (Real.exp (δ*n) / δ * (1-q)) := by
      exact mul_le_mul_of_nonneg_left (h₁.trans
        (mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hu))) (Real.exp_pos _).le
    _ = _ := by
      rw [← mul_assoc, ← mul_div_assoc, ← Real.exp_add, show x-2*δ*n+δ*n = x-δ*n by ring,
        mul_comm]

/-- Critical endpoint test. Here q is the ratio of the interior and critical
parameters, s the reciprocal distance along the branch, w the critical mass
and E the log ratio to the trial weight. -/
theorem critical_divergence {ι : Type} (size : ι → ℕ) (w E : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (q s : ℕ → ℝ) (hq : ∀ r, 0 ≤ q r) (hu : ∀ r, q r ≤ 1) (hs : ∀ r, 0 ≤ s r)
    (stationary : Tendsto (fun r ↦ s r * (1-q r)) atTop (𝓝 0))
    {δ M : ℝ} (hd : 0 < δ) (hm : 0 < M)
    (summable : ∀ r, Summable (fun i ↦
      w i * ((E i - 2*δ*size i) * (1-q r ^ size i))))
    (moment : Tendsto (fun r ↦ s r * ∑' i,
      w i * ((E i - 2*δ*size i) * (1-q r ^ size i))) atTop (𝓝 M)) :
    ¬ Summable (fun i ↦ w i * Real.exp (E i - δ*size i)) := by
  intro h
  have ht := stationary.mul_const (∑' i, w i * Real.exp (E i - δ*size i) / δ)
  rw [zero_mul] at ht
  apply hm.not_ge
  apply le_of_tendsto_of_tendsto moment ht
  filter_upwards with r
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hs r)
  rw [← tsum_mul_left]
  refine (summable r).tsum_le_tsum ?_ ((h.div_const δ).mul_left _)
  intro i
  have hb := mul_le_mul_of_nonneg_left (damp hd (hq r) (hu r) (size i) (E i)) (hw i)
  rwa [mul_left_comm (w i) (1-q r), ← mul_div_assoc] at hb

end
end Domino
