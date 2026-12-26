module

public import Growth1324.Lower.Analytic.Series.Continuation
public import Growth1324.Lower.Analytic.Series.ZeroMarker
public import Growth1324.Lower.Analytic.Reference.RedConvergence
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The physical shuffle sum along a regular branch

The local identification of the branch is an explicit input. The continuation,
the convergence of interior marks, and (for `0 < w` and left-continuous `T` and `Y`) the endpoint identity follow.
-/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {x y r w : ℝ} {T Y : ℝ → ℝ}

theorem marker_power (hu : Power r T) (p : Forest) :
    Power r (fun z ↦ chosen.marker (T z) p) := by
  induction p with
  | nil => exact Power.const zero_le_one
  | node u p _ ih =>
    exact ((Power.const zero_le_one).add ((Power.const (slope u).le).mul hu)).mul ih

theorem marker_mono (hx : 0 ≤ x) (hxy : x ≤ y) (p : Forest) :
    1 ≤ chosen.marker x p ∧ chosen.marker x p ≤ chosen.marker y p := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | node u p _ ih =>
    have a : 1 ≤ chosen.factor x u := le_add_of_nonneg_right (mul_nonneg (slope u).le hx)
    have b : chosen.factor x u ≤ chosen.factor y u :=
      add_le_add_right (mul_le_mul_of_nonneg_left hxy (slope u).le) _
    exact ⟨one_le_mul_of_one_le_of_one_le a ih.1,
      mul_le_mul b ih.2 (zero_le_one.trans ih.1) ((zero_le_one.trans a).trans b)⟩

theorem marker_cont (p : Forest) : Continuous (fun s ↦ chosen.marker s p) := by
  induction p with
  | nil => exact continuous_const
  | node u p _ ih =>
    exact (continuous_const.add (continuous_const.mul continuous_id')).mul ih

def term (p : Pair) (s t : ℝ) := t ^ size p * reference p * chosen.marker s p.2.mirror

theorem term_positive : PositiveTerms term := by
  intro r u v a b p
  exact ((b.pow _).mul (Power.const (reference_nn p))).mul (marker_power a _)

def Physical (T Y : ℝ → ℝ) (s : ℝ) := HasSum (fun p ↦ term p s (T s)) (Y s)

/-- Branch data at interior points, before the first turning point. -/
structure Regular (T Y : ℝ → ℝ) (w : ℝ) : Prop where
  interior : ∀ x ∈ Ioo 0 w,
    AnalyticAt ℝ T x ∧ AnalyticAt ℝ Y x ∧ 0 < T x ∧ 0 < deriv T x
  germ : ∀ᶠ x in 𝓝[>] 0, Physical T Y x

theorem Regular.physical (h : Regular T Y w) (hx : x ∈ Ioo 0 w) : Physical T Y x := by
  exact continue_sum term_positive h.interior h.germ x hx

theorem Regular.strict (h : Regular T Y w) : StrictMonoOn T (Ioo 0 w) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 w)
  · exact fun x hx ↦ (h.interior x hx).1.continuousAt.continuousWithinAt
  exact fun x hx ↦ (h.interior x (interior_subset hx)).2.2.2

theorem Regular.upper (h : Regular T Y w) (ht : ContinuousWithinAt T (Iio w) w)
    (hx : x ∈ Ioo 0 w) : T x < T w := by
  obtain ⟨y, l, u⟩ := exists_between hx.2
  have a : y ∈ Ioo 0 w := ⟨hx.1.trans l, u⟩
  refine (h.strict hx a l).trans_le (ge_of_tendsto ht.tendsto ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds u)]
    with z hz lz
  exact (h.strict a ⟨a.1.trans lz, hz⟩ lz).le

theorem term_range (p : Pair) {a b : ℝ} (hx : 0 ≤ x) (hy : x ≤ y)
    (ha : 0 ≤ a) (hb : a ≤ b) : term p x a ∈ Icc 0 (term p y b) := by
  have u := marker_mono hx hy p.2.mirror
  have v := mul_nonneg (pow_nonneg ha (size p)) (reference_nn p)
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hb (size p)) (reference_nn p)
  exact ⟨mul_nonneg v (zero_le_one.trans u.1),
    mul_le_mul e u.2 (zero_le_one.trans u.1) (v.trans e)⟩

theorem Regular.endpoint (h : Regular T Y w) (hw : 0 < w)
    (ht : ContinuousWithinAt T (Iio w) w) (hy : ContinuousWithinAt Y (Iio w) w) :
    Physical T Y w := by
  obtain ⟨x, hx⟩ := exists_between hw
  have hp := (h.interior x hx).2.2.1.trans (h.upper ht hx)
  refine endpoint_sum (f := fun s p ↦ term p s (T s))
    (fun p ↦ (term_range p hw.le le_rfl hp.le le_rfl).1) ?_ hy.tendsto ?_
  · intro p
    exact ((ht.tendsto.pow _).mul_const _).mul
      ((marker_cont p.2.mirror).continuousWithinAt.tendsto)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hw)]
    with s hs ls
  have a : s ∈ Ioo 0 w := ⟨ls, hs⟩
  exact ⟨h.physical a, fun p ↦ term_range p a.1.le a.2.le (h.interior s a).2.2.1.le
    (h.upper ht a).le⟩

theorem Physical.unmarked (h : Physical T Y x) (hx : 0 ≤ x) (ht : 0 ≤ T x) :
    Summable (fun p ↦ T x ^ size p * reference p) := by
  apply Summable.of_nonneg_of_le _ _ (HasSum.summable h)
  · exact fun p ↦ mul_nonneg (pow_nonneg ht _) (reference_nn _)
  exact fun p ↦ le_mul_of_one_le_right
    (mul_nonneg (pow_nonneg ht _) (reference_nn _)) (marker_mono hx le_rfl _).1

theorem Regular.interior_mark (h : Regular T Y w) {m : Menu} (t : Frozen m) (b : ℝ)
    (hx : x ∈ Ioo 0 w) :
    Summable (fun p ↦ T x ^ size p * reference p * mark t b p.1) := by
  obtain ⟨y, l, u⟩ := exists_between hx.2
  have a : y ∈ Ioo 0 w := ⟨hx.1.trans l, u⟩
  exact mark_summable t b (h.interior x hx).2.2.1.le (h.strict hx a l)
    ((h.physical a).unmarked a.1.le (h.interior y a).2.2.1.le)

/-- The comparison only needs identification of the signed sum sufficiently
near the endpoint. The extension `J` is supplied with a positive left derivative there. -/
theorem Regular.heavy_of_slope (h : Regular T Y w) (hw : 0 < w)
    (ht : HasDerivWithinAt T 0 (Iio w) w)
    {m : Menu} (t : Frozen m) {z b D : ℝ} (hz : 0 < z)
    (hb : b < t.baseline z (T w)) (J : ℝ → ℝ)
    (eval : ∀ᶠ s in 𝓝[<] w, J s = ∑' p, T s ^ size p * reference p * mark t b p.1)
    (der : HasDerivWithinAt J D (Iio w) w) (pos : 0 < D) : ¬ t.Small z := by
  obtain ⟨u, _, below, hu⟩ := exists_seq_strictMono_tendsto_nhdsWithin w
  have a := hu.eventually (eval.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hw)))
  obtain ⟨k, hk⟩ := eventually_atTop.1 a
  let y (r : ℕ) := u (r+k)
  have e (r : ℕ) := hk (r+k) (Nat.le_add_left k r)
  have hy (r : ℕ) : y r ∈ Ioo 0 w := ⟨(e r).2, below _⟩
  have yp (r : ℕ) := (h.interior _ (hy r)).2.2.1
  have up (r : ℕ) := h.upper ht.continuousWithinAt (hy r)
  let c : Curve := ⟨T, w, y, fun r ↦ (hy r).2, hu.comp (tendsto_add_atTop_nat k),
    (yp 0).trans (up 0), fun r ↦ (yp r).le, fun r ↦ (up r).le, ht⟩
  refine heavy t hz c hb up J der (fun r ↦ ?_) pos
  change HasSum (fun p ↦ T (u (r+k)) ^ size p * reference p * mark t b p.1) (J (u (r+k)))
  rw [(e r).1]
  exact (h.interior_mark t b (hy r)).hasSum

/-- A local bound on a blue statistic. It can have either sign. -/
def LinearWeight (G : Obs) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ p : Pair, |G p.1| ≤ K * (size p + 1 : ℝ)

theorem weight_mark {m : Menu} (t : Frozen m) (b : ℝ) : LinearWeight (mark t b) := by
  obtain ⟨K, hk, a⟩ := mark_bound t b
  exact ⟨K, hk, fun p ↦ (a p).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hk)⟩

theorem weight_one : LinearWeight (fun _ ↦ 1) := by
  refine ⟨1, zero_le_one, fun p ↦ ?_⟩
  simp

theorem Regular.weighted (h : Regular T Y w) {G : Obs} (hg : LinearWeight G)
    (hx : x ∈ Ioo 0 w) :
    Summable (fun p ↦ T x ^ size p * reference p * |G p.1| * chosen.marker x p.2.mirror) := by
  obtain ⟨K, hk, a⟩ := hg
  obtain ⟨y, l, u⟩ := exists_between hx.2
  have hy : y ∈ Ioo 0 w := ⟨hx.1.trans l, u⟩
  have tx := (h.interior x hx).2.2.1
  have ty := (h.interior y hy).2.2.1
  have hq : ‖T x / T y‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos tx ty), div_lt_one ty]
    exact h.strict hx hy l
  obtain ⟨C, hc⟩ :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hq).summable.tendsto_atTop_zero.bddAbove_range
  have hs : Summable (fun p ↦ term p y (T y)) := HasSum.summable (h.physical hy)
  refine Summable.of_nonneg_of_le ?_ ?_ (hs.mul_left ((C+1)*K))
  · intro p
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg tx.le _) (reference_nn _))
      (abs_nonneg _)) (zero_le_one.trans (marker_mono hx.1.le l.le _).1)
  intro p
  have bound : (size p + 1 : ℝ) * (T x / T y) ^ size p ≤ C + 1 := by
    rw [add_mul, one_mul]
    exact add_le_add (hc (Set.mem_range_self _)) (pow_le_one₀ (div_pos tx ty).le
      ((div_le_one ty).mpr (h.strict hx hy l).le))
  have v := marker_mono hx.1.le l.le p.2.mirror
  calc
    _ ≤ T x ^ size p * reference p * (K * (size p + 1 : ℝ)) * chosen.marker y p.2.mirror :=
      mul_le_mul (mul_le_mul_of_nonneg_left (a p)
        (mul_nonneg (pow_nonneg tx.le _) (reference_nn _))) v.2 (zero_le_one.trans v.1)
        (mul_nonneg (mul_nonneg (pow_nonneg tx.le _) (reference_nn _)) (by positivity))
    _ = ((size p + 1 : ℝ) * (T x / T y) ^ size p) * K * term p y (T y) := by
      rw [term, div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound hk)
      (term_range p hy.1.le le_rfl ty.le le_rfl).1

theorem Regular.dominated (h : Regular T Y w) {G M : Obs} (hg : LinearWeight G)
    (hx : x ∈ Ioo 0 w) (hm : ∀ p, |M p| ≤ chosen.marker x p) :
    Summable (fun p ↦ T x ^ size p * reference p * G p.1 * M p.2.mirror) := by
  refine (h.weighted hg hx).of_norm_bounded fun p ↦ ?_
  have a := mul_nonneg (pow_nonneg (h.interior x hx).2.2.1.le (size p)) (reference_nn p)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg a]
  exact mul_le_mul_of_nonneg_left (hm _) (mul_nonneg a (abs_nonneg _))

/-- The unmarked zero-marker sum, evaluated at a given size weight. -/
def baseValue (t : ℝ) := ∑' p, t ^ size p * reference p

theorem Regular.flat_roots (h : Regular T Y w) (hw : 0 < w)
    (ht : HasDerivWithinAt T 0 (Iio w) w) (hy : ContinuousWithinAt Y (Iio w) w)
    (da : HasDerivWithinAt (baseValue ∘ T) 0 (Iio w) w)
    {M : Obs} (hm : ∀ p, M p ∈ Icc 0 (cutCount p)) :
    HasDerivWithinAt (fun s ↦ ∑' p, T s ^ size p * reference p * M p.1)
      0 (Iio w) w := by
  obtain ⟨x, hx⟩ := exists_between hw
  have ct := ht.continuousWithinAt
  have hp := (h.interior x hx).2.2.1.trans (h.upper ct hx)
  refine flat_observed hm hp ht da ((h.endpoint hw ct hy).unmarked hw.le hp.le).hasSum ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hw)]
    with s hs ls
  have a : s ∈ Ioo 0 w := ⟨ls, hs⟩
  have b := (h.interior _ a).2.2.1
  exact ⟨⟨b, (h.upper ct a).le⟩, ((h.physical a).unmarked a.1.le b.le).hasSum⟩

end
end Domino.Motif.Eight
