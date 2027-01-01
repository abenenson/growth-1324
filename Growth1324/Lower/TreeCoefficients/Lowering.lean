module

public import Growth1324.Lower.TreeCoefficients.Elimination
public import Growth1324.Lower.TreeCoefficients.Rounding
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Lowering the residual sums and each scalar division. The exact equations
for positive degree are the two conclusions of `eliminate`. -/

namespace Growth1324.Lower.TreeCoefficients

open Finset

/-- A residual sum may keep a subset of the splits and lower both factors. -/
theorem lower_products {ι : Type*} {s u : Finset ι} (hs : s ⊆ u)
    {a b A B : ι → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ A i) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ B i)
    (hrest : ∀ i ∈ u, i ∉ s → 0 ≤ A i * B i) :
    0 ≤ ∑ i ∈ s, x * (a i * b i) ∧
      (∑ i ∈ s, x * (a i * b i)) ≤ ∑ i ∈ u, x * (A i * B i) := by
  refine ⟨sum_nonneg fun i hi =>
    mul_nonneg hx (mul_nonneg (ha i hi).1 (hb i hi).1), ?_⟩
  calc
    _ ≤ ∑ i ∈ s, x * (A i * B i) := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (mul_le_mul (ha i hi).2 (hb i hi).2 (hb i hi).1
        ((ha i hi).1.trans (ha i hi).2)) hx
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun i hi hn => mul_nonneg hx (hrest i hi hn)

/-- The checked denominator is an upper bound on the positive true one. -/
theorem lower_div {n d v : ℚ} {N D : ℝ} (h : divCheck n d v = true)
    (hn : (n : ℝ) ≤ N) (hd : D ≤ (d : ℝ)) (hD : 0 < D) :
    0 ≤ (v : ℝ) ∧ (v : ℝ) ≤ N / D := by
  obtain ⟨hd', hv, hv'⟩ := divCheck_iff.mp h
  exact ⟨hv, (le_div_iff₀ hD).mpr ((mul_le_mul_of_nonneg_left hd hv).trans
    (((le_div_iff₀ hd').mp hv').trans hn))⟩

variable {r c z v : ℚ} {C Z : ℝ} {t e : ℕ}

theorem checked_Z {b : ℕ → ℚ} {B : ℕ → ℝ}
    (hc : (c : ℝ) ≤ C) (hb : ∀ j ≤ t, (b j : ℝ) ≤ B j)
    (hd : 0 < 1 - 2 * (r : ℝ) ^ 2 * C)
    (hZ : Z = (∑ j ∈ range (t + 1), B j) / (1 - 2 * (r : ℝ) ^ 2 * C))
    (h : divCheck (∑ j ∈ range (t + 1), b j) (1 - 2 * r ^ 2 * c) z = true) :
    0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ Z := by
  rw [hZ]
  apply lower_div h _ _ hd
  · have hs : ((∑ j ∈ range (t + 1), b j : ℚ) : ℝ) =
        ∑ j ∈ range (t + 1), (b j : ℝ) := map_sum (Rat.castHom ℝ) b _
    rw [hs]
    exact sum_le_sum fun j hj => hb j (Nat.le_of_lt_succ (mem_range.mp hj))
  · push_cast
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hc (by positivity)) _

theorem checked_E {b : ℚ} {B E : ℝ}
    (hc : 0 ≤ (c : ℝ) ∧ (c : ℝ) ≤ C) (hb : (b : ℝ) ≤ B)
    (hz : 0 ≤ (z : ℝ) ∧ (z : ℝ) ≤ Z) (hd : 0 < 1 - (r : ℝ) ^ 2 * C)
    (hE : E = (B + (if e = t then (r : ℝ) ^ 2 * C * Z else 0)) / (1 - (r : ℝ) ^ 2 * C))
    (h : divCheck (b + (if e = t then r ^ 2 * c * z else 0)) (1 - r ^ 2 * c) v = true) :
    0 ≤ (v : ℝ) ∧ (v : ℝ) ≤ E := by
  rw [hE]
  apply lower_div h _ _ hd
  · by_cases he : e = t
    · simp only [ite_eq_left he, Rat.cast_add, Rat.cast_mul, Rat.cast_pow]
      exact add_le_add hb (mul_le_mul (mul_le_mul_of_nonneg_left hc.2 (sq_nonneg _))
        hz.2 hz.1 (mul_nonneg (sq_nonneg _) (hc.1.trans hc.2)))
    · simpa [he] using hb
  · push_cast
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hc.2 (sq_nonneg _)) _

/-- The factor from the retained root is outside the forest series. -/
theorem checked_tree (hq : (r : ℝ) < 1 / 2) (hz : (z : ℝ) ≤ Z)
    (h : divCheck (r ^ 2 * z) ((1 - r) ^ 2) v = true) :
    0 ≤ (v : ℝ) ∧ (v : ℝ) ≤ (r : ℝ) ^ 2 / (1 - (r : ℝ)) ^ 2 * Z := by
  rw [div_mul_eq_mul_div]
  apply lower_div h
  · push_cast
    exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)
  · simp
  · have : 0 < 1 - (r : ℝ) := by linarith
    positivity

end Growth1324.Lower.TreeCoefficients
