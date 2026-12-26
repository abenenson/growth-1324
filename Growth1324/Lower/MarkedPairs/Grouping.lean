module

public import Growth1324.Lower.Staircase.BoundedWeight
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Grouped witnesses and the critical sum

A group fixes the sizes, mark counts and total scores of a domino.
Reflection pairs two independent members. Repetitions can lose any
subexponential factor. Only a polynomial number of groups is needed
at each size.
-/
@[expose] public section
namespace Domino.Transfer
open Finset Filter Topology
open scoped Classical
noncomputable section

/-- Finite concatenation test for a group of weight W. For every allowed
loss b per double copy, a constant independent of the repetition count
must suffice. No summability or growth hypothesis is part of this test. -/
def Repeatable (z W : ℝ) : Prop :=
  ∀ b : ℝ, 1 < b → ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r →
    ∃ f : Factors z, (W^2)^r ≤ C * b^r * f.value

theorem Repeatable.le_one {z W : ℝ} (hz : 0 ≤ z) (hl : stanleyWilf1324*z < 1)
    (h : Repeatable z W) : W ≤ 1 := by
  by_contra! bad
  have hsq : 1 < W^2 := by nlinarith
  obtain ⟨b,hb,hbw⟩ := exists_between hsq
  obtain ⟨C,hc,rep⟩ := h b hb
  let K := ((1-stanleyWilf1324*z)⁻¹)^3
  have hb₀ := zero_lt_one.trans hb
  apply hbw.not_ge
  apply remove_boundary (C := max 1 (C*K)) hb₀
  intro r
  by_cases hr : r = 0
  · simp [hr]
  obtain ⟨f,hf⟩ := rep r (Nat.pos_of_ne_zero hr)
  calc
    _ ≤ C * b^r * f.value := hf
    _ ≤ C * b^r * K := mul_le_mul_of_nonneg_left (f.bound hz hl) (by positivity)
    _ = C*K*b^r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

variable {ι κ : Type} {z : ℝ} {size : ι → ℕ} {massOf : ι → ℝ}

/-- Finite tags need only have polynomially many distinct values at a fixed
size. Every finite subset with a common size and tag can be repeated. -/
structure Grouping (z : ℝ) (size : ι → ℕ) (massOf : ι → ℝ) (κ : Type) where
  tag : ι → κ
  degree : ℕ
  C : ℝ
  nn : 0 ≤ C
  count : ∀ n (t : Finset ι), (∀ i ∈ t, size i = n) →
    ((t.image tag).card : ℝ) ≤ C * (1 + (n:ℝ)^degree)
  copies : ∀ n a (t : Finset ι), (∀ i ∈ t, size i = n ∧ tag i = a) →
    Repeatable z (∑ i ∈ t, massOf i)

theorem Grouping.level (g : Grouping z size massOf κ) (hz : 0 ≤ z)
    (hl : stanleyWilf1324*z < 1) (n : ℕ) (t : Finset ι) (ht : ∀ i ∈ t, size i = n) :
    ∑ i ∈ t, massOf i ≤ g.C * (1 + (n:ℝ)^g.degree) := by
  refine le_trans ?_ (g.count n t ht)
  rw [← sum_fiberwise_of_maps_to (fun _ ↦ mem_image_of_mem g.tag)]
  calc
    _ ≤ ∑ _a ∈ t.image g.tag, (1:ℝ) := by
      apply sum_le_sum
      intro a _
      apply Repeatable.le_one hz hl
      apply g.copies n a
      exact fun i hi ↦ ⟨ht i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    _ = _ := by simp

/-- Polynomially many tag classes cost arbitrarily little exponential damping. -/
theorem Grouping.damped (g : Grouping z size massOf κ) (hz : 0 ≤ z)
    (hl : stanleyWilf1324*z < 1) (hn : ∀ i, 0 ≤ massOf i) {δ : ℝ} (hd : 0 < δ) :
    Summable (fun i ↦ massOf i * Real.exp (-δ * size i)) := by
  let M (n : ℕ) := g.C * (1 + (n:ℝ)^g.degree) * Real.exp (-δ*n)
  have hsum : Summable M := by
    have t := ((Real.summable_pow_mul_exp_neg_nat_mul 0 hd).add
      (Real.summable_pow_mul_exp_neg_nat_mul g.degree hd)).mul_left g.C
    simpa only [M, pow_zero, one_mul, add_mul, mul_assoc] using t
  refine summable_of_sum_le (c := ∑' n, M n)
    (fun i ↦ mul_nonneg (hn i) (Real.exp_pos _).le) ?_
  intro t
  refine le_trans ?_ (hsum.sum_le_tsum (t.image size)
    (fun n _ ↦ mul_nonneg (mul_nonneg g.nn (by positivity)) (Real.exp_pos _).le))
  rw [← sum_fiberwise_of_maps_to (fun _ ↦ mem_image_of_mem size)]
  apply sum_le_sum
  intro n _
  let u := t.filter fun i ↦ size i = n
  have hu : ∀ i ∈ u, size i = n := fun i hi ↦ (mem_filter.mp hi).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (g.level hz hl n u hu)
    (Real.exp_pos (-δ*n)).le)
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun i hi ↦ by rw [hu i hi])

/-- A positive critical derivative and finite repetition data imply a
lower bound on the ordinary permutation growth limit. -/
theorem critical_lower {target : ℝ} (positive : 0 < target)
    (w E : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (g : Grouping target⁻¹ size (fun i ↦ w i * Real.exp (E i)) κ)
    (q s : ℕ → ℝ) (hq : ∀ r, 0 ≤ q r) (hu : ∀ r, q r ≤ 1) (hs : ∀ r, 0 ≤ s r)
    (stationary : Tendsto (fun r ↦ s r * (1-q r)) atTop (𝓝 0))
    {δ M : ℝ} (hd : 0 < δ) (hm : 0 < M)
    (summable : ∀ r, Summable (fun i ↦
      w i * ((E i - 2*δ*size i) * (1-q r ^ size i))))
    (moment : Tendsto (fun r ↦ s r * ∑' i,
      w i * ((E i - 2*δ*size i) * (1-q r ^ size i))) atTop (𝓝 M)) :
    target ≤ stanleyWilf1324 := by
  by_contra! bad
  have hl : stanleyWilf1324 * target⁻¹ < 1 := by
    rwa [← div_eq_mul_inv, div_lt_one positive]
  apply critical_divergence size w E hw q s hq hu hs stationary hd hm summable moment
  have t := g.damped (inv_nonneg.mpr positive.le) hl
    (fun i ↦ mul_nonneg (hw i) (Real.exp_pos _).le) hd
  simpa only [mul_assoc, ← Real.exp_add, neg_mul, ← sub_eq_add_neg] using t

end
end Domino.Transfer
