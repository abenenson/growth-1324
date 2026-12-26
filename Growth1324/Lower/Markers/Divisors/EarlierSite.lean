module

public import Growth1324.Lower.Markers.Divisors.DivisorOrder

/-! # The earlier site from a nonnegative value of the second divisor -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D s r : ℝ}

theorem Turn.site_continuous (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (i : Option ℕ) : ContinuousOn (siteDiv i (T w)) (Ioo 0 w) := by
  intro s hs
  have j := h.end_block o hs i
  have piv := h.site_pivots o (hs.2.le.trans h.small) i
  have a : AnalyticAt ℝ (siteDiv i (T w)) s :=
    (redDiv_analytic (T w) hs.1).sub (analytic_J (j.solve piv zeroSix 1) (T w))
  exact a.continuousAt.continuousWithinAt

theorem Turn.promoted_site (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hr : r ∈ Ioo 0 w) (high : 0 ≤ siteDiv none (T w) r) (d : ℕ) :
    ∃ s ∈ Ioo (p (T w)) r, (siteBlock (some d) (T w) s).Pivots ∧
      siteDiv (some d) (T w) s = 0 := by
  have hp := (p_bounds h.size_pos h.upper).1
  have lt := (h.site_above_red o hr high).1
  have ct := (h.site_continuous o (some d)).mono (Icc_subset_Ioo hp hr.2)
  have lo := (h.below_red o ⟨hp,o.small⟩ le_rfl (some d)).trans_lt (neg_neg_of_pos h.size_pos)
  have hi := high.trans_lt (h.site_strict o hr d)
  obtain ⟨s,hs,hz⟩ := intermediate_value_Ioo lt.le ct (show 0 ∈ Ioo
    (siteDiv (some d) (T w) (p (T w))) (siteDiv (some d) (T w) r) from ⟨lo,hi⟩)
  exact ⟨s,hs,h.site_pivots o ((hs.2.trans hr.2).le.trans h.small) _,hz⟩

theorem Turn.promoted_site_of_pos (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hr : r ∈ Ioo 0 w) (high : 0 < siteDiv none (T w) r) :
    ∃ s ∈ Ioo (p (T w)) r, (siteBlock (some 0) (T w) s).Pivots ∧
      siteDiv (some 0) (T w) s = 0 := h.promoted_site o hr high.le 0

theorem Turn.no_promoted (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (noneZero : ∀ s ∈ Ioo 0 w, siteDiv (some 0) (T w) s ≠ 0) (hr : r ∈ Ioo 0 w) :
    siteDiv none (T w) r < 0 := by
  by_contra! high
  obtain ⟨s,hs,_,e⟩ := h.promoted_site o hr high 0
  exact noneZero s ⟨(p_bounds h.size_pos h.upper).1.trans hs.1,hs.2.trans hr.2⟩ e

/-- Every interior zero admits a least interior zero of the same divisor. -/
theorem Turn.first_zero (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hr : r ∈ Ioo 0 w) {i : Option ℕ} (hz : siteDiv i (T w) r = 0) :
    ∃ s, IsLeast {x | x ∈ Ioo 0 w ∧ siteDiv i (T w) x = 0} s := by
  have hp := (p_bounds h.size_pos h.upper).1
  have sub : Icc (p (T w)) r ⊆ Ioo 0 w := Icc_subset_Ioo hp hr.2
  have ct := (h.site_continuous o i).mono sub
  let S := Icc (p (T w)) r ∩ siteDiv i (T w) ⁻¹' ({0} : Set ℝ)
  have cl : IsClosed S := ct.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have cp : IsCompact S := isCompact_Icc.of_isClosed_subset cl inter_subset_left
  have mem : r ∈ S := ⟨⟨(h.site_above_red o hr hz.ge).1.le,le_rfl⟩,hz⟩
  obtain ⟨s,hs,le⟩ := cp.exists_isLeast ⟨r,mem⟩
  refine ⟨s,⟨sub hs.1,hs.2⟩,?_⟩
  rintro x ⟨hx,eq⟩
  rcases le_total r x with a|a
  · exact hs.1.2.trans a
  exact le ⟨⟨(h.site_above_red o hx eq.ge).1.le,a⟩,eq⟩

theorem Turn.first_sites (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hr : r ∈ Ioo 0 w) (hz : siteDiv none (T w) r = 0) :
    ∃ a b, IsLeast {x | x ∈ Ioo 0 w ∧ siteDiv (some 0) (T w) x = 0} a ∧
      IsLeast {x | x ∈ Ioo 0 w ∧ siteDiv none (T w) x = 0} b ∧ p (T w) < a ∧ a < b := by
  obtain ⟨b,hb⟩ := h.first_zero o hr hz
  obtain ⟨s,hs,_,e⟩ := h.promoted_site o hb.1.1 hb.1.2.ge 0
  have m : s ∈ Ioo 0 w := ⟨(p_bounds h.size_pos h.upper).1.trans hs.1,hs.2.trans hb.1.1.2⟩
  obtain ⟨a,ha⟩ := h.first_zero o m e
  exact ⟨a,b,ha,hb,(h.site_above_red o ha.1.1 ha.1.2.ge).1,
    (ha.2 (show s ∈ _ from ⟨m,e⟩)).trans_lt hs.2⟩

/-- The second zero is an input. Neither derivative occurs in the construction. -/
theorem Turn.earlier_anchor (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hr : r ∈ Ioo 0 w) (hz : siteDiv none (T w) r = 0) :
    ∃ s ∈ Ioo (p (T w)) r, (siteBlock (some 0) (T w) s).Pivots ∧
      siteDiv (some 0) (T w) s = 0 ∧ T w ≤ redDiv (T w) s ∧
      siteDiv none (T w) s ≤ -siteFloor (T w) ∧
      ∀ a c, anchored (some 0) true (node c a) (T w) =
        chosen.J s (T w) ((siteBlock (some 0) (T w) s).solve
          (sourceVector (some 0) a c s (T w)) 0) / chosen.cs s (T w) := by
  obtain ⟨s,hs,piv,e⟩ := h.promoted_site o hr hz.ge 0
  have m : s ∈ Ioo 0 w := ⟨(p_bounds h.size_pos h.upper).1.trans hs.1,hs.2.trans hr.2⟩
  obtain ⟨_,b,c,u⟩ := h.site_order o m 0
  exact ⟨s,hs,piv,e,by linarith only [e,u],by linarith only [e,b,c],
    fun a c ↦ h.end_cancel o m (some 0) a c piv e⟩

end
end Domino.Motif.Eight
