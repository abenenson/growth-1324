module

public import Growth1324.Lower.Analytic.Shuffles.CoefficientBound

/-! # Flatness of zero-marker constants

`flat_constant` derives the left derivative from the actual unmarked
series and its flatness. It needs no derivatives of moving cancellation
sites and does not divide a source by a vanishing kernel.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Filter Finset Topology Weights
noncomputable section

/-- Group the actual shuffle sum into the finite layers. -/
theorem grouped {x A : ℝ} (h : HasSum (fun p ↦ x ^ size p * reference p) A) :
    HasSum (fun n ↦ x ^ n * totalCoeff n) A := by
  apply (h.tsum_fiberwise size).congr_fun
  intro n
  have e : size ⁻¹' {n} = (pairs n : Set Pair) := by
    ext p
    exact (mem_pairs n p).symm
  rw [e, totalCoeff, observed, mul_sum]
  refine Eq.trans ?_ (Finset.tsum_subtype (pairs n) (fun p ↦ x ^ size p * reference p)).symm
  refine sum_congr rfl fun p hp ↦ ?_
  rw [(mem_pairs _ _).mp hp, mul_one]

/-- The observed series shifted by one, to pay for the extra parent. -/
def shifted (b : ℕ → ℝ) (x : ℝ) := ∑' n, x ^ (n+1) * b n

variable {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Set.Icc 0 (2 * totalCoeff (n+1)))
include hb

theorem shift_sum {x A : ℝ} (hx : 0 ≤ x)
    (h : HasSum (fun p ↦ x ^ size p * reference p) A) :
    HasSum (fun n ↦ x ^ (n+1) * b n) (shifted b x) := by
  apply Summable.hasSum
  have hs := ((summable_nat_add_iff 1).mpr (grouped h).summable).mul_left 2
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (pow_nonneg hx _) (hb n).1) ?_ hs
  intro n
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb n).2 (pow_nonneg hx _)

theorem shift_le {x y A B : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (ha : HasSum (fun p ↦ x ^ size p * reference p) A)
    (hc : HasSum (fun p ↦ y ^ size p * reference p) B) :
    shifted b y - shifted b x ∈ Set.Icc 0 (2 * (B - A)) := by
  have h := (shift_sum hb (hx.trans hxy) hc).sub (shift_sum hb hx ha)
  constructor
  · apply hasSum_le _ hasSum_zero h
    intro n
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx hxy _) (hb n).1)
  have k := (hasSum_nat_add_iff' 1).mpr ((grouped hc).sub (grouped ha))
  simp only [sum_range_one, pow_zero, sub_self, sub_zero] at k
  apply hasSum_le _ h (k.mul_left 2)
  intro n
  rw [← sub_mul, ← sub_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb n).2
    (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy _))

theorem constant_sum {x A : ℝ} (hx : 0 < x)
    (h : HasSum (fun p ↦ x ^ size p * reference p) A) :
    HasSum (fun n ↦ x ^ n * b n) (shifted b x / x) := by
  apply ((shift_sum hb hx.le h).div_const x).congr_fun
  intro n
  rw [pow_succ]
  field_simp

/-- Flatness for any of the unweighted zero-marker constants.
The hypotheses on the unmarked series concern only the left germ and endpoint. -/
theorem flat_constant {T A : ℝ → ℝ} {w : ℝ} (ht : 0 < T w)
    (dt : HasDerivWithinAt T 0 (Set.Iio w) w)
    (da : HasDerivWithinAt A 0 (Set.Iio w) w)
    (endSum : HasSum (fun p ↦ T w ^ size p * reference p) (A w))
    (near : ∀ᶠ s in 𝓝[<] w, T s ∈ Set.Ioc 0 (T w) ∧
      HasSum (fun p ↦ T s ^ size p * reference p) (A s)) :
    HasDerivWithinAt (fun s ↦ ∑' n, T s ^ n * b n) 0 (Set.Iio w) w := by
  have hn : w ∉ Set.Iio w := by simp
  have h : HasDerivWithinAt (fun s ↦ shifted b (T s)) 0 (Set.Iio w) w := by
    rw [hasDerivWithinAt_iff_tendsto_slope' hn]
    have lim := ((hasDerivWithinAt_iff_tendsto_slope' hn).mp da).const_mul 2
    rw [mul_zero] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
    · filter_upwards [near, self_mem_nhdsWithin] with s hs lt
      have k := (shift_le hb hs.1.1.le hs.1.2 hs.2 endSum).1
      rw [slope_def_field]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp k))
        (sub_nonpos.mpr (le_of_lt lt))
    filter_upwards [near, self_mem_nhdsWithin] with s hs lt
    have k := (shift_le hb hs.1.1.le hs.1.2 hs.2 endSum).2
    rw [slope_def_field, slope_def_field, ← mul_div_assoc, ← neg_sub w s,
      ← neg_sub (shifted b (T w)), ← neg_sub (A w), mul_neg, neg_div_neg_eq, neg_div_neg_eq]
    exact div_le_div_of_nonneg_right k (sub_nonneg.mpr (le_of_lt lt))
  have k := h.div dt ht.ne'
  simp only [zero_mul, mul_zero, sub_zero, zero_div] at k
  refine k.congr_of_eventuallyEq ?_ (constant_sum hb ht endSum).tsum_eq
  filter_upwards [near] with s hs
  exact (constant_sum hb hs.1.1 hs.2).tsum_eq

omit hb

/-- Recover the sum on actual shuffles from any nonnegative degree identity. -/
theorem from_layers {F : Pair → ℝ} (hf : ∀ p, 0 ≤ F p) {A : ℝ}
    (h : HasSum (fun n ↦ ∑ p ∈ pairs n, F p) A) : HasSum F A := by
  have hs : Summable F := by
    refine summable_of_sum_le (c := A) hf fun s ↦ ?_
    rw [← h.tsum_eq]
    refine le_trans ?_ (h.summable.sum_le_tsum (s.image size)
      fun _ _ ↦ sum_nonneg fun p _ ↦ hf p)
    rw [← sum_fiberwise_of_maps_to (fun _ ↦ mem_image_of_mem size)]
    refine sum_le_sum fun n _ ↦ sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ hf p)
    exact fun p hp ↦ (mem_pairs _ _).mpr (mem_filter.mp hp).2
  have ht : HasSum (fun n ↦ ∑ p ∈ pairs n, F p) (∑' p, F p) := by
    apply (hs.hasSum.tsum_fiberwise size).congr_fun
    intro n
    have e : size ⁻¹' {n} = (pairs n : Set Pair) := by
      ext p
      exact (mem_pairs n p).symm
    rw [e]
    exact (Finset.tsum_subtype (pairs n) F).symm
  exact (ht.unique h) ▸ hs.hasSum

/-- The coefficient bound gives convergence even at a physical endpoint. -/
theorem observed_sum {M : Obs} (hm : ∀ f, M f ∈ Set.Icc 0 (cutCount f))
    {x A : ℝ} (hx : 0 < x) (h : HasSum (fun p ↦ x ^ size p * reference p) A) :
    HasSum (fun p ↦ x ^ size p * reference p * M p.1)
      (∑' n, x ^ n * observed M n) := by
  apply from_layers (fun p ↦ mul_nonneg
    (mul_nonneg (pow_nonneg hx.le _) (reference_nn p)) (hm p.1).1)
  apply (constant_sum (observed_bound M hm) hx h).summable.hasSum.congr_fun
  intro n
  rw [observed, mul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [(mem_pairs _ _).mp hp, mul_assoc]

/-- Zero left derivative on actual forest pairs for any such root mark. -/
theorem flat_observed {M : Obs} (hm : ∀ f, M f ∈ Set.Icc 0 (cutCount f))
    {T A : ℝ → ℝ} {w : ℝ} (ht : 0 < T w)
    (dt : HasDerivWithinAt T 0 (Set.Iio w) w)
    (da : HasDerivWithinAt A 0 (Set.Iio w) w)
    (endSum : HasSum (fun p ↦ T w ^ size p * reference p) (A w))
    (near : ∀ᶠ s in 𝓝[<] w, T s ∈ Set.Ioc 0 (T w) ∧
      HasSum (fun p ↦ T s ^ size p * reference p) (A s)) :
    HasDerivWithinAt (fun s ↦ ∑' p, T s ^ size p * reference p * M p.1)
      0 (Set.Iio w) w := by
  apply (flat_constant (observed_bound M hm) ht dt da endSum near).congr_of_eventuallyEq
  · filter_upwards [near] with s hs
    exact (observed_sum hm hs.1.1 hs.2).tsum_eq
  exact (observed_sum hm ht endSum).tsum_eq

end
end Domino.Motif.Eight
