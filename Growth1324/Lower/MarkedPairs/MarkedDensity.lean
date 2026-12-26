module

public import Growth1324.Lower.MarkedPairs.Grouping

/-! # From individual marked densities to the critical sum

A finite sum of signed log contributions only needs separate limits
for its marks. The normalization is the slope of the total size mark.
-/
@[expose] public section
namespace Domino.Transfer
open Finset Filter Topology
noncomputable section

variable {ι : Type} {n : ι → ℕ} {w : ι → ℝ} {q s : ℕ → ℝ}
  {u v : ι → ℝ} {x y : ℝ}

/-- A statistic has finite marked sums and the stated one-sided slope. -/
structure Slope (n : ι → ℕ) (w : ι → ℝ) (q s : ℕ → ℝ) (u : ι → ℝ) (x : ℝ) : Prop where
  finite : ∀ r, Summable (fun i ↦ w i * (u i * (1-q r ^ n i)))
  limit : Tendsto (fun r ↦ s r * ∑' i, w i * (u i * (1-q r ^ n i))) atTop (𝓝 x)

theorem Slope.add (hu : Slope n w q s u x) (hv : Slope n w q s v y) :
    Slope n w q s (fun i ↦ u i + v i) (x+y) := by
  constructor
  · intro r
    simpa only [add_mul,mul_add] using (hu.finite r).add (hv.finite r)
  refine (hu.limit.add hv.limit).congr' (Eventually.of_forall fun r ↦ ?_)
  simp only [add_mul,mul_add,(hu.finite r).tsum_add (hv.finite r)]

theorem Slope.scale (hu : Slope n w q s u x) (c : ℝ) :
    Slope n w q s (fun i ↦ c * u i) (c*x) := by
  have h (r : ℕ) (i : ι) :
      w i * (c*u i * (1-q r ^ n i)) = c * (w i * (u i * (1-q r ^ n i))) := by ring
  constructor
  · intro r
    simp only [h]
    exact (hu.finite r).mul_left _
  refine (hu.limit.const_mul c).congr' (Eventually.of_forall fun r ↦ ?_)
  simp only [h,tsum_mul_left]
  ring

theorem Slope.total {α : Type} (t : Finset α) (f : α → ι → ℝ) (d : α → ℝ)
    (h : ∀ a, Slope n w q s (f a) (d a)) :
    Slope n w q s (fun i ↦ ∑ a ∈ t, f a i) (∑ a ∈ t, d a) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    constructor
    · simp
    simp
  | @insert a t ha ih =>
    simpa only [sum_insert ha] using (h a).add ih

/-- A positive finite log test suffices. The marks may be correlated.
Only their individual slopes divided by the total size slope occur. -/
theorem density_lower {α κ : Type} [Fintype α] {g N : ℝ}
    (hg : 0 < g) (hw : ∀ i, 0 ≤ w i) (hq : ∀ r, 0 ≤ q r) (hu : ∀ r, q r ≤ 1)
    (hs : ∀ r, 0 ≤ s r) (stationary : Tendsto (fun r ↦ s r * (1-q r)) atTop (𝓝 0))
    (hN : 0 < N) (total : Slope n w q s (fun i ↦ (n i:ℝ)) N)
    (c : ℝ) (cost density : α → ℝ) (mark : α → ι → ℝ)
    (laws : ∀ a, Slope n w q s (mark a) (density a * N))
    (test : 0 < c + ∑ a, cost a * density a)
    (data : Grouping g⁻¹ n (fun i ↦ w i *
      Real.exp (c * n i + ∑ a, cost a * mark a i)) κ) :
    g ≤ stanleyWilf1324 := by
  let δ := (c + ∑ a, cost a * density a)/4
  have hd : 0 < δ := by unfold δ; positivity
  have ht := (total.scale c).add (Slope.total univ _ _ fun a ↦ (laws a).scale (cost a))
  have hm := ht.add (total.scale (-(2*δ)))
  simp only [neg_mul, ← sub_eq_add_neg] at hm
  have hp : 0 < c*N + (∑ a, cost a * (density a * N)) - 2*δ*N := by
    simp only [← mul_assoc, ← sum_mul, ← add_mul]
    unfold δ
    nlinarith only [mul_pos test hN]
  exact critical_lower hg w _ hw data q s hq hu hs stationary hd hp hm.finite hm.limit

open scoped Classical

/-- A fixed number of linearly bounded integer counters gives the required
polynomial tag bound. Signed scores can be offset by a multiple of size. -/
def counters {z : ℝ} {d K : ℕ} (tag : ι → Fin d → ℕ)
    (bound : ∀ i j, tag i j < K * max 1 (n i))
    (copies : ∀ m a (t : Finset ι), (∀ i ∈ t, n i = m ∧ tag i = a) →
      Repeatable z (∑ i ∈ t, w i)) : Grouping z n w (Fin d → ℕ) where
  tag := tag
  degree := d
  C := (K:ℝ)^d
  nn := by positivity
  copies := copies
  count := by
    intro m t ht
    let : DecidableEq (Fin d → ℕ) := fun a b ↦ Classical.propDecidable (a = b)
    let box := Fintype.piFinset (fun _ : Fin d ↦ range (K * max 1 m))
    refine le_trans (b := (box.card:ℝ)) (Nat.cast_le.mpr (card_le_card ?_)) ?_
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact Fintype.mem_piFinset.mpr fun j ↦ mem_range.mpr (ht i hi ▸ bound i j)
    simp only [box, Fintype.card_piFinset, card_range, prod_const, card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rcases le_total 1 m with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left zero_le_one
    rw [max_eq_left h, Nat.cast_one, one_pow]
    exact le_add_of_nonneg_right (by positivity)

end
end Domino.Transfer
