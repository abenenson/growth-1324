module

public import Growth1324.Lower.Analytic.Crossing.EndpointGerms

/-! # A finite-dimensional site test for the physical marker -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

/-- Independent marker and vertical variables. -/
def divAt8 (k : Option ℕ) (t : ℝ) (z : ℝ × ℝ) :=
  (frozenBlock k (z.1,t,z.2)).divisor z.1

def verticalSlope (t a s y : ℝ) :=
  let J := fderiv ℝ (residual8 t a) (s,y)
  (-J (1,0)) / J (0,1)

/-- Require pivots throughout `Z` and signs on the full endpoint fibers. The slope test applies only at residual zeros.
No infinite sums occur in these obligations. -/
structure SiteBox (k : Option ℕ) (l r t a b : ℝ) (Z : ℝ → Set ℝ) : Prop where
  safe : ∀ s ∈ Icc l r, ∀ y ∈ Icc a b, safeAt s t y
  trap : ∀ s ∈ Icc l r, ∀ y ∈ Icc a b, vertical s t a y = 0 → y ∈ Z s
  piv : ∀ s ∈ Icc l r, ∀ y ∈ Z s, (frozenBlock k (s,t,y)).Pivots
  low : ∀ y ∈ Z l, divAt8 k t (l,y) < 0
  high : ∀ y ∈ Z r, 0 < divAt8 k t (r,y)
  rise : ∀ s ∈ Ioo l r, ∀ y ∈ Z s, vertical s t a y = 0 →
    fderiv ℝ (residual8 t a) (s,y) (0,1) ≠ 0 ∧ DifferentiableAt ℝ (divAt8 k t) (s,y) ∧
    0 < fderiv ℝ (divAt8 k t) (s,y) (1,verticalSlope t a s y)

def site8 (k : Option ℕ) (t l r s : ℝ) :=
  s ∈ Ioo l r ∧ siteDiv k t s = 0 ∧ deriv (siteDiv k t) s ≠ 0 ∧
    (∀ u ∈ Icc l r, siteDiv k t u = 0 → u = s) ∧
    ∀ a c, anchored k true (node c a) t =
      chosen.J s t ((siteBlock k t s).solve (sourceVector k a c s t) 0) / chosen.cs s t

variable {T Y : ℝ → ℝ} {w D l r : ℝ} {Z : ℝ → Set ℝ} {k : Option ℕ}

/-- A site test gives an actual simple zero and the cancellation identity for every label. -/
theorem Turn.box_site (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hl : 0 < l) (lr : l ≤ r) (hr : r < w)
    (box : SiteBox k l r (T w) (Y w + kernel8 (w,T w,Y w) / chosen.cs w (T w)) (Y w) Z) :
    ∃ s, site8 k (T w) l r s ∧ markerValue (T w) s ∈ Z s := by
  rw [← h.base_formula] at box
  have sub (s : ℝ) (hs : s ∈ Icc l r) : s ∈ Ioo 0 w :=
    ⟨hl.trans_le hs.1,hs.2.trans_lt hr⟩
  have strip (s : ℝ) (hs : s ∈ Icc l r) : markerValue (T w) s ∈ Icc (baseValue (T w)) (Y w) :=
    h.strip_range (Ioo_subset_Icc_self (sub s hs))
  have sa (s : ℝ) (hs : s ∈ Icc l r) := box.safe s hs _ (strip s hs)
  have eq (s : ℝ) (hs : s ∈ Icc l r) := h.vertical_zero (sub s hs) (sa s hs)
  have z (s : ℝ) (hs : s ∈ Icc l r) := box.trap s hs _ (strip s hs) (eq s hs)
  have div (s : ℝ) (hs : s ∈ Icc l r) := h.marker_divisor o (sub s hs) (sa s hs) k
  have piv (s : ℝ) (hs : s ∈ Icc l r) : (siteBlock k (T w) s).Pivots := by
    rw [(h.marker_block o (sub s hs) (sa s hs) k).self_of_nhds]
    exact box.piv s hs _ (z s hs)
  have rise (s : ℝ) (hs : s ∈ Ioo l r) : 0 < deriv (siteDiv k (T w)) s := by
    have c := Ioo_subset_Icc_self hs
    obtain ⟨nz,d,e⟩ := box.rise s hs _ (z s c) (eq s c)
    have m := (h.marker_analytic (sub s c)).differentiableAt.hasDerivAt
    have v := d.hasFDerivAt.comp_hasDerivAt_of_eq s ((hasDerivAt_id' s).prodMk m) rfl
    rw [(div s c).deriv_eq]
    apply lt_of_lt_of_eq _ v.deriv.symm
    rw [h.marker_deriv (sub s c) (sa s c) nz]
    exact e
  have a := left_mem_Icc.mpr lr
  have b := right_mem_Icc.mpr lr
  have lo : siteDiv k (T w) l < 0 := by
    rw [(div l a).self_of_nhds]
    exact box.low _ (z l a)
  have hi : 0 < siteDiv k (T w) r := by
    rw [(div r b).self_of_nhds]
    exact box.high _ (z r b)
  obtain ⟨s,hs,v⟩ := h.isolate_site o k hl lr hr piv rise lo hi
  exact ⟨s,⟨hs,v⟩,z s (Ioo_subset_Icc_self hs)⟩

end
end Domino.Motif.Eight
