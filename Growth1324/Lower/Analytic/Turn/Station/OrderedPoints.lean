module

public import Growth1324.Lower.Analytic.Turn.Station.KernelSupport

/-! # Comparing the reduced stationary slope at ordered points

Only the upper point needs a sign check on the vertical derivative. The
comparison allows the size, marker and value to change together.
-/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Set
noncomputable section

variable {x y : Point}

/-- The marker correction leaves the vertical partial unchanged. -/
theorem Fz_mono : MonotoneOn (part false F) rect := by
  intro x hx y hy le
  have h := ordered_remainder
  have e := (h.up.1.2 false).base.mono hx hy le
  change fderiv ℝ upF x (0,0,1) ≤ fderiv ℝ upF y (0,0,1) at e
  change fderiv ℝ F x (0,0,1) ≤ fderiv ℝ F y (0,0,1)
  simpa only [h.upF_dir hx,h.upF_dir hy,add_zero,mul_zero,sub_zero] using e

theorem Gs_nonneg (hx : x ∈ rect) : 0 ≤ part true G x := by
  have h := ordered_remainder
  have e := (h.up.2.2 true).base.nn x hx
  change 0 ≤ fderiv ℝ upG x (1,0,0) at e
  change 0 ≤ fderiv ℝ G x (1,0,0)
  simpa only [h.upG_dir hx,add_zero] using e

theorem Gs_mono : MonotoneOn (part true G) rect := by
  intro x hx y hy le
  have h := ordered_remainder
  have e := (h.up.2.2 true).base.mono hx hy le
  change fderiv ℝ upG x (1,0,0) ≤ fderiv ℝ upG y (1,0,0) at e
  rw [h.upG_dir hx,h.upG_dir hy] at e
  exact le_of_add_le_add_right e

/-- Retain the full difference of the two size-marker products. -/
theorem Fs_gain (hx : x ∈ rect) (hy : y ∈ rect) (le : x ≤ y) :
    part true F x + 2*chosen.ell*(T y*S y - T x*S x) ≤ part true F y := by
  have h := ordered_remainder
  have e := (h.up.1.2 true).base.mono hx hy le
  change fderiv ℝ upF x (1,0,0) ≤ fderiv ℝ upF y (1,0,0) at e
  rw [h.upF_dir hx,h.upF_dir hy] at e
  change fderiv ℝ F x (1,0,0) + 2*chosen.ell*(T y*S y - T x*S x) ≤
    fderiv ℝ F y (1,0,0)
  linarith only [e]

/-- A sign test at the upper point suffices for the reduced slope comparison. -/
theorem slopeGain (hx : x ∈ rect) (hy : y ∈ rect) (le : x ≤ y)
    (neg : part false G y < 0) :
    M x + 2*chosen.ell*(T y*S y - T x*S x) ≤ M y := by
  have h := ordered_remainder
  have q : part false F x * part true G x / (-part false G x) ≤
      part false F y * part true G y / (-part false G y) :=
    div_le_div₀ (mul_nonneg (h.Fz hy) (Gs_nonneg hy))
      (mul_le_mul (Fz_mono hx hy le) (Gs_mono hx hy le) (Gs_nonneg hx) (h.Fz hy))
      (neg_pos.mpr neg) (neg_le_neg (h.Gz hx hy le))
  rw [div_neg,div_neg] at q
  unfold M
  rw [sub_eq_add_neg,sub_eq_add_neg (part true F y),add_right_comm]
  exact add_le_add (Fs_gain hx hy le) q

theorem slopeMono (hx : x ∈ rect) (hy : y ∈ rect) (le : x ≤ y)
    (neg : part false G y < 0) : M x ≤ M y := by
  have e : T x*S x ≤ T y*S y := mul_le_mul le.2.1 le.1 hx.1.1 hy.1.2.1
  have k : 0 ≤ 2*chosen.ell := mul_nonneg (by norm_num) (le_trans (by norm_num) ell_lower.le)
  exact (le_add_of_nonneg_right (mul_nonneg k (sub_nonneg.mpr e))).trans (slopeGain hx hy le neg)

/-- The vertical sign and the two one-sided comparisons characterize the
uniform bounds on a nonempty product interval. -/
theorem slopeCorners_iff {l u : Point} {r : ℝ} (le : l ≤ u) (sub : Icc l u ⊆ rect) :
    (part false G u < 0 ∧ -r < M l ∧ M u < r) ↔
      ∀ p ∈ Icc l u, part false G p < 0 ∧ |M p| < r := by
  have a := left_mem_Icc.mpr le
  have b := right_mem_Icc.mpr le
  constructor
  · rintro ⟨neg,lo,hi⟩ p hp
    have n := (ordered_remainder.Gz (sub hp) (sub b) hp.2).trans_lt neg
    exact ⟨n,abs_lt.mpr ⟨lo.trans_le (slopeMono (sub a) (sub hp) hp.1 n),
      (slopeMono (sub hp) (sub b) hp.2 neg).trans_lt hi⟩⟩
  intro h
  exact ⟨(h u b).1,(abs_lt.mp (h l a).2).1,(abs_lt.mp (h u b).2).2⟩

def seedLo : Point := (center.1,tlo,center.2.2-1/10^32)
def seedHi : Point := (center.1,thi,center.2.2+1/10^32)
def wideLo : Point := (left,tlo,zlo)
def wideHi : Point := (finish,thi,zhi)

theorem seedEnds : seedLo ∈ seed ∧ seedHi ∈ seed := by
  have le : seedLo ≤ seedHi := by
    norm_num [seedLo,seedHi,tlo,thi,center,Prod.le_def]
  exact ⟨left_mem_Icc.mpr le,right_mem_Icc.mpr le⟩

theorem wideEnds : wideLo ∈ wide ∧ wideHi ∈ wide := by
  obtain ⟨_,a,b,c,_,_,d,_,_,e,_⟩ := geometry
  have le : wideLo ≤ wideHi := ⟨(a.trans (b.trans c)).le,d.le,e.le⟩
  exact ⟨left_mem_Icc.mpr le,right_mem_Icc.mpr le⟩

theorem seed_wide : seed ⊆ wide := by
  apply Icc_subset_Icc <;> norm_num [Prod.le_def,left,finish,zlo,zhi,center]

theorem wide_in_domain : wide ⊆ domain := by
  obtain ⟨a,_,_,_,_,b,_,_,c,_⟩ := geometry
  exact Icc_subset_Icc ⟨le_trans (by norm_num) a,b.le,c.le⟩ le_rfl

theorem wide_rect : wide ⊆ rect := by
  exact wide_in_domain.trans domain_rect

theorem seed_rect : seed ⊆ rect := by
  exact seed_wide.trans wide_rect

theorem narrowFromCorners (neg : part false G seedHi < 0)
    (lo : -(1/10^29) < M seedLo) (hi : M seedHi < 1/10^29) :
    ∀ p ∈ seed, |M p| < 1/10^29 := by
  have le : seedLo ≤ seedHi := seedEnds.1.2
  exact fun p hp ↦ ((slopeCorners_iff le seed_rect).mp ⟨neg,lo,hi⟩ p hp).2

theorem wideFromCorners (neg : part false G wideHi < 0)
    (lo : -(1/10^10) < M wideLo) (hi : M wideHi < 1/10^10) :
    ∀ p ∈ wide, |M p| < 1/10^10 := by
  have le : wideLo ≤ wideHi := wideEnds.1.2
  exact fun p hp ↦ ((slopeCorners_iff le wide_rect).mp ⟨neg,lo,hi⟩ p hp).2

/-- Any strict upper bound for the value partial of `G` at `wideHi` holds throughout `domain`. -/
theorem verticalFromCorner {b : ℝ} (top : part false G wideHi < b) :
    ∀ p ∈ domain, part false G p < b := by
  intro p hp
  exact (ordered_remainder.Gz (domain_rect hp) (wide_rect wideEnds.2) hp.2).trans_lt top

/-- Recover the vertical, slope and narrow fields from five scalar comparisons. -/
theorem slopeChecksOfCorners (top : part false G wideHi < -1/20)
    (wl : -(1/10^10) < M wideLo) (wh : M wideHi < 1/10^10)
    (sl : -(1/10^29) < M seedLo) (sh : M seedHi < 1/10^29) :
    (∀ p ∈ wide, part false G p < -1/20) ∧
    (∀ p ∈ wide, |M p| < 1/10^10) ∧ ∀ p ∈ seed, |M p| < 1/10^29 := by
  have n := top.trans (by norm_num : (-1:ℝ)/20 < 0)
  have s := verticalFromCorner n seedHi (wide_in_domain (seed_wide seedEnds.2))
  exact ⟨fun p hp ↦ verticalFromCorner top p (wide_in_domain hp),
    wideFromCorners n wl wh,narrowFromCorners s sl sh⟩

end
end Domino.Motif.Eight.Station
