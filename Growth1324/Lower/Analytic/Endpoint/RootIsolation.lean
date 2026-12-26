module

public import Growth1324.Lower.Analytic.Endpoint.SiteDerivatives
public import Mathlib.Analysis.Convex.Deriv

/-! # Physical root isolation below a stationary turn -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s : ℝ}

/-- Residual at fixed size. The last argument is the free vertical coordinate. -/
def vertical (s t a y : ℝ) := kernel8 (s,t,y) + chosen.cs s t * (y-a)

theorem Turn.sum_end (h : Turn T Y w D) : Physical T Y w := by
  exact h.regular.endpoint h.pos h.flat.continuousWithinAt h.slope.continuousWithinAt

/-- Nonnegative marker coefficients confine the physical root to a closed strip. -/
theorem Turn.strip_range (h : Turn T Y w D) (hs : s ∈ Icc 0 w) :
    localValue s (T w) ∈ Icc (baseValue (T w)) (Y w) := by
  have k := h.sum_end
  have u (p : Pair) := term_range p hs.1 hs.2 h.size_pos.le (le_refl (T w))
  have m : Summable (fun p ↦ term p s (T w)) :=
    Summable.of_nonneg_of_le (fun p ↦ (u p).1) (fun p ↦ (u p).2) (HasSum.summable k)
  constructor
  · exact (k.unmarked h.pos.le h.size_pos.le).tsum_le_tsum (fun p ↦
      le_mul_of_one_le_right (mul_nonneg (pow_nonneg h.size_pos.le _) (reference_nn p))
        (marker_mono hs.1 le_rfl _).1) m
  rw [← HasSum.tsum_eq k]
  exact m.tsum_le_tsum (fun p ↦ (u p).2) (HasSum.summable k)

theorem Turn.left_local (h : Turn T Y w D) (hs : s ∈ Icc 0 w) :
    ContinuousWithinAt (fun x ↦ localValue s (T x)) (Iio w) w := by
  have c : ContinuousOn (localValue s) (Icc 0 (T w)) := by
    refine continuousOn_tsum (f := fun p t ↦ term p s t)
      (fun p ↦ by unfold term; fun_prop) (HasSum.summable h.sum_end) ?_
    intro p t ht
    have a := term_range p hs.1 hs.2 ht.1 ht.2
    rw [Real.norm_eq_abs,abs_of_nonneg a.1]
    exact a.2
  refine (c _ (right_mem_Icc.mpr h.size_pos.le)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.flat.continuousWithinAt.tendsto,?_⟩)
  filter_upwards [h.near] with x hx
  exact ⟨(h.interior x hx.1).2.2.1.le,(h.regular.upper h.flat.continuousWithinAt hx.1).le⟩

theorem Turn.left_base (h : Turn T Y w D) :
    ContinuousWithinAt (fun x ↦ baseValue (T x)) (Iio w) w := by
  simpa only [localValue,term,marker_zero,mul_one,baseValue] using
    h.left_local (left_mem_Icc.mpr h.pos.le)

/-- The physical series satisfies the scalar equation even at the limiting size. -/
theorem Turn.vertical_zero (h : Turn T Y w D) (hs : s ∈ Ioo 0 w)
    (safe : safeAt s (T w) (localValue s (T w))) :
    vertical s (T w) (baseValue (T w)) (localValue s (T w)) = 0 := by
  have sm := hs.2.le.trans h.small
  have k := kernel8_smooth (x := (s,T w,localValue s (T w))) sm h.size_pos.le h.upper safe
  have t := h.flat.continuousWithinAt
  have v := h.left_local (Ioo_subset_Icc_self hs)
  have j := (continuousWithinAt_const (b := s)).prodMk (t.prodMk v)
  have c : ContinuousWithinAt (fun x ↦ chosen.cs s (T x)) (Iio w) w :=
    (t.const_mul _).mul_const _
  have l := (k.1.continuousAt.tendsto.comp j.tendsto).add
    (c.mul (v.sub h.left_base)).tendsto
  refine tendsto_nhds_unique l (tendsto_const_nhds.congr' ?_)
  filter_upwards [h.near,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs.2),
    j.tendsto.eventually k.2] with x hx sx safe'
  have le := (show s < x from sx).le
  have a := h.regular.kernel8_value hx.1 hs.1 le sm hx.2.1 safe'
  have e := (h.regular.red weight_one hx.1 hs.1 le).value
  rw [h.regular.zero_value hx.1,h.regular.six_site weight_one hx.1 hs.1.le le,
    ← local_series] at e
  change 0 = kernel8 (s,T x,localValue s (T x)) + chosen.cs s (T x) *
    (localValue s (T x) - baseValue (T x))
  rw [a,rawK]
  linear_combination e

/-- At an interior marker, with safety throughout the strip, convexity and the sign tests enclose the physical value for `l` in the strip and `r` at least its lower end. -/
theorem Turn.vertical_bracket (h : Turn T Y w D) (hs : s ∈ Ioo 0 w)
    {l r : ℝ} (hl : l ∈ Icc (baseValue (T w)) (Y w))
    (safe : ∀ y ∈ Icc (baseValue (T w)) (Y w), safeAt s (T w) y)
    (cv : ConvexOn ℝ (Icc (baseValue (T w)) (Y w)) (vertical s (T w) (baseValue (T w))))
    (start : vertical s (T w) (baseValue (T w)) (baseValue (T w)) < 0)
    (low : vertical s (T w) (baseValue (T w)) l < 0)
    (high : 0 < vertical s (T w) (baseValue (T w)) r)
    (hr : baseValue (T w) ≤ r) : localValue s (T w) ∈ Ioo l r := by
  have v := h.strip_range (Ioo_subset_Icc_self hs)
  have e := h.vertical_zero hs (safe _ v)
  have a := left_mem_Icc.mpr (v.1.trans v.2)
  constructor
  · by_contra! le
    exact e.not_lt ((cv.convex_lt 0).segment_subset ⟨a,start⟩ ⟨hl,low⟩
      (Icc_subset_segment ⟨v.1,le⟩)).2
  by_contra! le
  exact high.not_ge ((cv.convex_le 0).segment_subset ⟨a,start.le⟩ ⟨v,e.le⟩
    (Icc_subset_segment ⟨hr,le⟩)).2

end
end Domino.Motif.Eight
