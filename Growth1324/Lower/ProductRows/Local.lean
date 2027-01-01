module

public import Growth1324.Lower.IntegerSplit.Local

@[expose] public section

/-!
# The inequality of one row

A row says that a value V is at least F times a sum of products μ * α * β. The integers v, f, m, a, b
stand for V, F, μ, α, β in units of 1 / s. A load p of the row is divided among the products,
k for each of them. `dot_bound` compares the potentials on both sides. The number e of a product is an
allowance for a payment that was rounded up.
-/

namespace Growth1324.Lower.ProductRows
open IntegerSplit

variable {τ : Type*}

theorem product_pot {s m a b : ℕ} {μ α β : ℝ} (hs : 0 < s) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hμ : (m : ℝ) / s ≤ μ) (hα : 0 < α) (hβ : 0 < β) :
    pot s a α + pot s b β ≤ pot (s ^ 3) (m * a * b) (μ * α * β) := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h : 1 ≤ μ * s / m := (one_le_div hm').2 ((div_le_iff₀ hs').1 hμ)
  unfold pot
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  calc
    _ = α * β * s ^ 2 / (a * b) * 1 := by field_simp
    _ ≤ α * β * s ^ 2 / (a * b) * (μ * s / m) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by push_cast; field_simp

theorem factor_pot {s f v w : ℕ} {F V t : ℝ} (hs : 0 < s) (hf : 0 < f) (hv : 0 < v) (hw : 0 < w)
    (hF : 0 < F) (ht : 0 < t) (value : v * s ^ 3 ≤ f * w) (below : F * t ≤ V) :
    pot s f F + pot (s ^ 3) w t ≤ pot s v V := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have h : (s : ℝ) ^ 3 / (f * w) ≤ 1 / v := by
    rw [div_le_div_iff₀ (by positivity) hv', one_mul, mul_comm]
    exact_mod_cast value
  have hV : 0 < V := (mul_pos hF ht).trans_le below
  unfold pot
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  calc
    _ = F * t * s * (s ^ 3 / (f * w)) := by push_cast; field_simp
    _ ≤ V * s * (1 / v) := mul_le_mul (mul_le_mul_of_nonneg_right below hs'.le) h
      (by positivity) (by positivity)
    _ = _ := by field_simp

private theorem sum_shares (l : List τ) (k e : τ → ℕ) (r : τ → ℝ) (p q t : ℝ) :
    (l.map fun i => (k i : ℝ) * q + (p * (r i / t) + e i - k i)).sum =
      (l.map k).sum * q + (p * ((l.map r).sum / t) + (l.map e).sum - (l.map k).sum) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast
    ring

/-- The row inequality for a list of products with a common factor. -/
theorem dot_bound (l : List τ) {s p f v : ℕ} {m a b k e : τ → ℕ} {μ α β : τ → ℝ} {F V : ℝ}
    (hs : 0 < s) (hv : 0 < v) (hF : 0 < F) (hμ : ∀ i ∈ l, (m i : ℝ) / s ≤ μ i)
    (hα : ∀ i ∈ l, 0 < α i) (hβ : ∀ i ∈ l, 0 < β i)
    (value : v * s ^ 3 ≤ f * (l.map fun i => m i * a i * b i).sum)
    (below : F * (l.map fun i => μ i * α i * β i).sum ≤ V)
    (total : (l.map k).sum = p)
    (shares : ∀ i ∈ l, k i * (l.map fun i => m i * a i * b i).sum ≤ (p + e i) * (m i * a i * b i)) :
    p * pot s f F + (l.map fun i => k i * (pot s (a i) (α i) + pot s (b i) (β i))).sum ≤
      p * pot s v V + (l.map e).sum := by
  set w := (l.map fun i => m i * a i * b i).sum with hw
  set t := (l.map fun i => μ i * α i * β i).sum with ht
  have pos : 0 < f * w := (Nat.mul_pos hv (Nat.pow_pos hs)).trans_le value
  have f0 : 0 < f := Nat.pos_of_mul_pos_right pos
  have w0 : 0 < w := Nat.pos_of_mul_pos_left pos
  have μ0 : ∀ i ∈ l, 0 ≤ μ i := fun i h => (by positivity : (0 : ℝ) ≤ m i / s).trans (hμ i h)
  have r0 : ∀ i ∈ l, 0 ≤ μ i * α i * β i := fun i h =>
    mul_nonneg (mul_nonneg (μ0 i h) (hα i h).le) (hβ i h).le
  have r1 : ∀ i ∈ l, 0 < m i * a i * b i → 0 < μ i * α i * β i := by
    intro i h q
    have m0 : 0 < m i := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right q)
    exact mul_pos (mul_pos (lt_of_lt_of_le (by positivity) (hμ i h)) (hα i h)) (hβ i h)
  have le : ∀ i ∈ l, μ i * α i * β i ≤ t := fun i h =>
    List.single_le_sum (by simpa using r0) _ (List.mem_map_of_mem h)
  have t0 : 0 < t := by
    by_contra! no
    apply w0.ne'
    rw [hw, List.sum_eq_zero_iff]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro i h
    by_contra! q
    exact ((r1 i h (Nat.pos_of_ne_zero q)).trans_le (le i h)).not_ge no
  have each : ∀ i ∈ l, (k i : ℝ) * (pot s (a i) (α i) + pot s (b i) (β i)) ≤
      k i * pot (s ^ 3) w t + (p * (μ i * α i * β i / t) + e i - k i) := by
    intro i h
    have part := share (Nat.pow_pos (n := 3) hs) w0 t0 (r0 i h) (le i h) (r1 i h) (shares i h)
    by_cases hk : k i = 0
    · simpa [hk] using part
    have q : 0 < m i * a i * b i := by
      by_contra! z
      have := shares i h
      rw [Nat.eq_zero_of_le_zero z, Nat.mul_zero] at this
      exact (Nat.mul_pos (Nat.pos_of_ne_zero hk) w0).not_ge this
    have q' := Nat.pos_of_mul_pos_right q
    have bound := mul_le_mul_of_nonneg_left
      (product_pot hs (Nat.pos_of_mul_pos_right q') (Nat.pos_of_mul_pos_left q')
        (Nat.pos_of_mul_pos_left q) (hμ i h) (hα i h) (hβ i h)) (Nat.cast_nonneg (α := ℝ) (k i))
    linarith only [part, bound]
  have sum := List.sum_le_sum each
  rw [sum_shares, ← ht, div_self t0.ne', total] at sum
  have row := mul_le_mul_of_nonneg_left (factor_pot hs f0 hv w0 hF t0 value below)
    (Nat.cast_nonneg (α := ℝ) p)
  linarith only [sum, row]

end Growth1324.Lower.ProductRows

open Growth1324.Lower.ProductRows
