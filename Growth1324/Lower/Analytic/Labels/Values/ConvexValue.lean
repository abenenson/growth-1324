module

public import Growth1324.Lower.Markers.States.ShapeSum
public import Growth1324.Lower.Analytic.Turn.Station.KernelSupport
public import Growth1324.Lower.Analytic.Crossing.EndpointGerms

/-! # The value coordinate below a turn, from convexity in both variables

The undepthed divisor at a marker `s` is an explicit function of `s`, of the turn size and
of one number, `markerValue (T w) s`. That number is a root of the convex residual
`vertical`. `Turn.vertical_bracket` starts at the zero-marker value, where the residual must
be negative. Here the starting point can instead be a certified lower bound in the
strip.

Two facts justify such a start. The residual is convex on the whole certified rectangle. The physical value is
convex in the marker, because every coefficient of its series is. A secant through two earlier
markers is therefore a proven lower bound, and the bracket may start there. -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s t : ℝ}

/-! ## 1. Shape in the marker -/

/-- At the turn size the physical value is nonnegative, monotone and convex in the marker. -/
theorem Turn.value_K (h : Turn T Y w D) : MarkerK (Icc 0 w) (markerValue (T w)) := by
  have k := h.sum_end
  refine MarkerK.series (F := fun p x ↦ term p x (T w)) (convex_Icc 0 w) (fun p ↦ ?_)
    (fun x hx ↦ ?_)
  · exact (MarkerK.const (convex_Icc 0 w)
      (mul_nonneg (pow_nonneg h.size_pos.le (size p)) (reference_nn p))).mul
        ((marker_K p.2.mirror).restrict (fun _ hx ↦ hx.1) (convex_Icc 0 w))
  have u (p : Pair) := term_range p hx.1 hx.2 h.size_pos.le (le_refl (T w))
  have m : Summable (fun p ↦ term p x (T w)) :=
    Summable.of_nonneg_of_le (fun p ↦ (u p).1) (fun p ↦ (u p).2) (HasSum.summable k)
  exact m.hasSum

theorem Turn.value_end (h : Turn T Y w D) : markerValue (T w) w = Y w :=
  HasSum.tsum_eq h.sum_end

theorem Turn.value_strip (h : Turn T Y w D) (hs : s ∈ Icc 0 w) :
    markerValue (T w) s ∈ Icc (baseValue (T w)) (Y w) := h.strip_range hs

/-- A convex function lies above the extension of a chord. The premise `e` is linear in the
certified ends, so it can be tested on integers. -/
theorem secant_below {I : Set ℝ} {f : ℝ → ℝ} (cv : ConvexOn ℝ I f) {a b c ua lb m : ℝ}
    (ha : a ∈ I) (hc : c ∈ I) (ab : a < b) (bc : b < c) (up : f a ≤ ua) (lo : lb ≤ f b)
    (e : m*(b-a) ≤ lb*(c-a)-ua*(c-b)) : m ≤ f c := by
  have p := sub_pos.mpr ab
  have q := sub_pos.mpr bc
  have j := cv.slope_mono_adjacent ha hc ab bc
  rw [div_le_div_iff₀ p q] at j
  have u := mul_le_mul_of_nonneg_right up q.le
  have v := mul_le_mul_of_nonneg_right lo (add_pos p q).le
  refine le_of_mul_le_mul_right ?_ p
  linear_combination j+u+v+e

/-! ## 2. Shape in the value coordinate -/

/-- The ordered remainder is convex along the value axis on the certified rectangle. -/
theorem remainder_convex (hs : s ∈ Icc (0:ℝ) (1/2)) (ht : t ∈ Icc (0:ℝ) (9/50)) :
    ConvexOn ℝ (Icc 1 (13/5)) (fun y ↦ Station.remainder (s,t,y)) := by
  have p {y : ℝ} (hy : y ∈ Icc (1:ℝ) (13/5)) : ((s,t,y) : Point) ∈ Station.rect :=
    ⟨⟨hs.1,ht.1,hy.1⟩,⟨hs.2,ht.2,hy.2⟩⟩
  have d {y : ℝ} (hy : y ∈ Icc (1:ℝ) (13/5)) :
      HasDerivAt (fun y ↦ Station.remainder (s,t,y))
        (Station.part false Station.remainder (s,t,y)) y := by
    have j := (Station.ordered_remainder.base.an (s,t,y) (p hy)).differentiableAt.hasFDerivAt
    exact j.comp_hasDerivAt_of_eq y
      ((hasDerivAt_const y s).prodMk ((hasDerivAt_const y t).prodMk (hasDerivAt_id' y))) rfl
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun y hy ↦ (d hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (d (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy le
  rw [(d (interior_subset hx)).deriv,(d (interior_subset hy)).deriv]
  exact (Station.ordered_remainder.2 false).base.mono (p (interior_subset hx))
    (p (interior_subset hy)) ⟨le_rfl,le_rfl,le⟩

/-- All other terms of the residual are affine in the value. -/
theorem vertical_convex (hs : s ∈ Icc (0:ℝ) (1/2)) (ht : t ∈ Icc (0:ℝ) (9/50)) (a : ℝ) :
    ConvexOn ℝ (Icc 1 (13/5)) (vertical s t a) := by
  have j := remainder_convex hs ht
  refine ⟨j.1,fun x hx y hy p q hp hq e ↦ ?_⟩
  have r := j.2 hx hy hp hq e
  simp only [smul_eq_mul] at r ⊢
  simp only [vertical,Station.decompose]
  linear_combination r-(1-chosen.cs s t*a)*e

/-! ## 3. A bracket from any proven lower bound -/

/-- Choose `m` between `1` and the physical value with `m ≤ r` and negative residual. Convexity follows on the rectangle.
Taking `m = baseValue (T w)` recovers the starting point of `Turn.vertical_bracket`. -/
theorem Turn.bracket_from (h : Turn T Y w D) (hs : s ∈ Ioo 0 w) (small : s ≤ 1/2)
    (time : T w ≤ 9/50) (bot : 1 ≤ baseValue (T w)) (top : Y w ≤ 13/5) {m l r : ℝ}
    (known : m ≤ markerValue (T w) s) (hm : 1 ≤ m) (hl : l ∈ Icc (1:ℝ) (13/5)) (mr : m ≤ r)
    (start : vertical s (T w) (baseValue (T w)) m < 0)
    (low : vertical s (T w) (baseValue (T w)) l < 0)
    (high : 0 < vertical s (T w) (baseValue (T w)) r) :
    markerValue (T w) s ∈ Ioo l r := by
  have v := h.value_strip (Ioo_subset_Icc_self hs)
  have i : markerValue (T w) s ∈ Icc (1:ℝ) (13/5) := ⟨bot.trans v.1,v.2.trans top⟩
  have ht : T w ∈ Icc (0:ℝ) (9/50) := ⟨h.size_pos.le,time⟩
  have hx : ((s,T w,markerValue (T w) s) : Point) ∈ Station.rect :=
    ⟨⟨hs.1.le,ht.1,i.1⟩,⟨small,ht.2,i.2⟩⟩
  have e : vertical s (T w) (baseValue (T w)) (markerValue (T w) s) = 0 :=
    h.vertical_zero hs (Station.safe_rect.safe hx)
  have cv := vertical_convex ⟨hs.1.le,small⟩ ht (baseValue (T w))
  have a : m ∈ Icc (1:ℝ) (13/5) := ⟨hm,known.trans i.2⟩
  constructor
  · by_contra! le
    exact e.not_lt ((cv.convex_lt 0).segment_subset ⟨a,start⟩ ⟨hl,low⟩
      (Icc_subset_segment ⟨known,le⟩)).2
  by_contra! le
  exact high.not_ge ((cv.convex_le 0).segment_subset ⟨a,start.le⟩ ⟨i,e.le⟩
    (Icc_subset_segment ⟨mr,le⟩)).2

/-! ## 4. The divisor as an explicit scalar expression -/

/-- No label, no anchor and no other premise about the menu enters. -/
theorem Turn.divisor_explicit (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Ioo 0 w)
    (small : s ≤ 1/2) (time : T w ≤ 9/50) (bot : 1 ≤ baseValue (T w)) (top : Y w ≤ 13/5)
    (k : Option ℕ) :
    siteDiv k (T w) s = (frozenBlock k (s,T w,markerValue (T w) s)).divisor s := by
  have v := h.value_strip (Ioo_subset_Icc_self hs)
  have hx : ((s,T w,markerValue (T w) s) : Point) ∈ Station.rect :=
    ⟨⟨hs.1.le,h.size_pos.le,bot.trans v.1⟩,⟨small,time,v.2.trans top⟩⟩
  exact (h.marker_divisor o hs (Station.safe_rect.safe hx) k).self_of_nhds

end
end Domino.Motif.Eight
