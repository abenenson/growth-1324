module

public import Growth1324.Lower.TreeCoefficients.Branch
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! Scalar elimination after the split by root flags. The prefix index is inclusive. -/

namespace Growth1324.Lower.TreeCoefficients

open Finset

variable {t : ℕ} {x C Z p : ℝ} {B E : ℕ → ℝ}

/-- Forget a prefix on a finite family of choices, preserving multiplicities. -/
theorem sum_prefix {ι : Type*} (s : Finset ι) (k : ι → ℕ) (w : ι → ℝ)
    (hk : ∀ i ∈ s, k i ≤ t) :
    (∑ e ∈ range (t + 1), ∑ i ∈ s with k i = e, w i) = ∑ i ∈ s, w i :=
  sum_fiberwise_of_maps_to (g := k)
    (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hk i hi))) w

/-- This counts the distinguished slot even for `t = 0`. -/
theorem sum_distinguished (t : ℕ) (v : ℝ) :
    (∑ e ∈ range (t + 1), if e = t then v else 0) = v :=
  sum_ite_eq_of_mem' _ t (fun _ => v) (mem_range.mpr (Nat.lt_succ_self t))

/-- The two omitted sums when the remainder, respectively the children, carry
all the positive degree. In the second sum every child prefix contributes. -/
theorem omitted_sums (hZ : ∑ j ∈ range (t + 1), E j = Z)
    (x C : ℝ) {e : ℕ} (he : e ≤ t) :
    (∑ j ∈ range (t + 1), if j = e then x * C * E j else 0) = x * C * E e ∧
    (∑ j ∈ range (t + 1), if e = t then x * E j * C else 0) =
      (if e = t then x * C * Z else 0) := by
  refine ⟨sum_ite_eq_of_mem' _ e (fun j => x * C * E j)
    (mem_range.mpr (Nat.lt_succ_of_le he)), ?_⟩
  by_cases h : e = t
  · simp only [ite_eq_left h, ← sum_mul, ← mul_sum, hZ]
    ring
  · simp [h]

/-- At degree zero the empty forest contributes one and there is one prefix.
The bound on the series chooses the branch. -/
theorem degree_zero (hp : 1 / 4 ≤ p) (hq : p < 1 / 2)
    (hZ : ∑ e ∈ range (0 + 1), E e = Z)
    (hrec : E 0 = 1 + p ^ 2 * Z * E 0) (hb : Z ≤ 2) :
    Z = smallRoot p ∧ E 0 = smallRoot p := by
  have h : E 0 = Z := by simpa using hZ
  rw [h] at hrec
  have hz := eq_smallRoot_of_le_two hp hq
    (show Z = 1 + p ^ 2 * Z ^ 2 by rw [sq Z, ← mul_assoc]; exact hrec) hb
  exact ⟨hz, h.trans hz⟩

/-- Summing the positive-degree equations leaves two copies of the same term.
No sign assumption on the residual sums is needed for elimination. -/
theorem eliminate (hZ : ∑ e ∈ range (t + 1), E e = Z)
    (hrec : ∀ e ≤ t, E e = B e + x * C * E e + (if e = t then x * C * Z else 0))
    (hz : 0 < 1 - 2 * x * C) (he : 0 < 1 - x * C) :
    Z = (∑ e ∈ range (t + 1), B e) / (1 - 2 * x * C) ∧
    ∀ e ≤ t, E e = (B e + (if e = t then x * C * Z else 0)) / (1 - x * C) := by
  have hs : (∑ e ∈ range (t + 1), E e) =
      ∑ e ∈ range (t + 1), (B e + x * C * E e + (if e = t then x * C * Z else 0)) :=
    sum_congr rfl fun e h => hrec e (Nat.le_of_lt_succ (mem_range.mp h))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hZ, sum_distinguished] at hs
  constructor
  · apply (eq_div_iff hz.ne').mpr
    linear_combination hs
  · intro e h
    apply (eq_div_iff he.ne').mpr
    linear_combination hrec e h

end Growth1324.Lower.TreeCoefficients
