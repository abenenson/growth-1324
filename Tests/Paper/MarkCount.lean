import Growth1324.Lower.Finite.Units.ManyUnits
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The number of marks on one side

Section 4.6, "The window". -/

namespace PaperLower
open Domino.Reverse
open Finset
noncomputable section

variable {α : Type} [Fintype α] (w : Words α)

/-- The probability of m independent units. -/
def independentLaw {m : ℕ} (v : Fin m → α) : ℝ := ∏ i, w.p (v i)

theorem independentLaw_nonneg {m : ℕ} (v : Fin m → α) : 0 ≤ independentLaw w v :=
  prod_nonneg fun _ _ ↦ w.nn _

private theorem cons_law {m : ℕ} (a : α) (v : Fin m → α) :
    independentLaw w (Fin.cons a v : Fin (m+1) → α) = w.p a * independentLaw w v := by
  simp only [independentLaw,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

private theorem one_unit (x : ℝ) (c : ℝ) :
    ∑ a, w.p a * ((x + ((w.len a : ℝ) - w.mean))^2 + c) = x^2 + w.variance + c := by
  have centre : ∑ a, w.p a * ((w.len a : ℝ) - w.mean) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,w.total,one_mul]
    exact sub_self _
  have e (a : α) : w.p a * ((x + ((w.len a : ℝ) - w.mean))^2 + c) =
      w.p a * (x^2 + c) + 2 * x * (w.p a * ((w.len a : ℝ) - w.mean)) +
        w.p a * ((w.len a : ℝ) - w.mean)^2 := by ring
  simp only [e,sum_add_distrib,← sum_mul,← mul_sum,w.total,centre]
  change 1 * (x^2 + c) + 2 * x * 0 + w.variance = _
  ring

private theorem second_moment (m : ℕ) (x : ℝ) :
    ∑ v : Fin m → α, independentLaw w v * (x + ∑ i, ((w.len (v i) : ℝ) - w.mean))^2 =
      x^2 + m * w.variance := by
  induction m generalizing x with
  | zero => simp [independentLaw]
  | succ m ih =>
    rw [Domino.Transport.Batch.cons_sum]
    have inner (a : α) : ∑ v : Fin m → α, independentLaw w (Fin.cons a v : Fin (m+1) → α) *
        (x + ∑ i, ((w.len ((Fin.cons a v : Fin (m+1) → α) i) : ℝ) - w.mean))^2 =
          w.p a * ((x + ((w.len a : ℝ) - w.mean))^2 + m * w.variance) := by
      rw [← ih,mul_sum]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [cons_law,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      ring
    rw [sum_congr rfl fun a _ ↦ inner a,one_unit]
    push_cast
    ring

/-- The probabilities of m independent units add up to 1. -/
theorem independentLaw_sum (m : ℕ) : ∑ v : Fin m → α, independentLaw w v = 1 := by
  have e := prod_univ_sum (fun _ : Fin m ↦ (univ : Finset α)) (fun _ a ↦ w.p a)
  rw [Fintype.piFinset_univ] at e
  simp only [independentLaw]
  rw [← e]
  exact prod_eq_one fun _ _ ↦ w.total

/-- 𝔼(𝒩_tot − m𝒩̄)² = m Var 𝒩 for the number 𝒩_tot of marks of m independent units. -/
theorem count_variance (m : ℕ) :
    ∑ v : Fin m → α, independentLaw w v * ((∑ i, (w.len (v i) : ℝ)) - m * w.mean)^2 =
      m * w.variance := by
  have h := second_moment w m 0
  have e (v : Fin m → α) : 0 + ∑ i, ((w.len (v i) : ℝ) - w.mean) =
      (∑ i, (w.len (v i) : ℝ)) - m * w.mean := by
    rw [zero_add,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [e] at h
  rw [h]
  ring

/-- 𝔼|𝒩_tot − m𝒩̄| ≤ (m Var 𝒩)^{1/2}. The law of one unit is given as in (37). -/
theorem count_deviation (m : ℕ) :
    ∑ v : Fin m → α, independentLaw w v * |(∑ i, (w.len (v i) : ℝ)) - m * w.mean| ≤
      Real.sqrt (m * w.variance) := by
  let Y (v : Fin m → α) : ℝ := (∑ i, (w.len (v i) : ℝ)) - m * w.mean
  let μ : ℝ := ∑ v, independentLaw w v * |Y v|
  have nn : 0 ≤ ∑ v, independentLaw w v * (|Y v| - μ)^2 :=
    sum_nonneg fun v _ ↦ mul_nonneg (independentLaw_nonneg w v) (sq_nonneg _)
  have e (v : Fin m → α) : independentLaw w v * (|Y v| - μ)^2 =
      independentLaw w v * Y v ^ 2 - 2 * μ * (independentLaw w v * |Y v|) +
        independentLaw w v * μ^2 := by
    rw [← sq_abs (Y v)]
    ring
  have square : ∑ v, independentLaw w v * (|Y v| - μ)^2 = m * w.variance - μ^2 := by
    simp only [e,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul]
    rw [independentLaw_sum,show ∑ v, independentLaw w v * Y v ^ 2 = m * w.variance from
      count_variance w m]
    change m * w.variance - 2 * μ * μ + 1 * μ^2 = _
    ring
  rw [square] at nn
  exact (le_abs_self μ).trans (Real.abs_le_sqrt (sub_nonneg.mp nn))

/-- info: 'PaperLower.count_variance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_variance
/-- info: 'PaperLower.count_deviation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_deviation

end
end PaperLower
