module

public import Growth1324.Lower.Markers.Divisors.EarlierSite

/-! # Response comparisons, endpoint clients and boundary checks -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights Forest Set
noncomputable section

variable {s t a b r : ℝ} {Q Z : Six} {T Y : ℝ → ℝ} {w D : ℝ}

theorem pivot_reciprocal :
    (1+p t)/v t = 1/u t := by rw [u, one_div, inv_div]

theorem scaled_pair {q z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (da : 0 < 1-a*chosen.x) (hq : 0 ≤ q) (hp : 0 ≤ chosen.x*q+z) :
    ScaledLE ((1-b*chosen.x)/(1-a*chosen.x)) (q+a*z) (q+b*z) := by
  refine ⟨(mul_nonneg da.le hq).trans (scaled_coord ha hq hp).2,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ da]
  linarith only [mul_nonneg (sub_nonneg.mpr hab) hp]

/-- Compare any two admissible nonnegative feedback values at the same marker. -/
theorem response_increment (ht : 0 < t) (hs : 0 ≤ s) (hq : Q.NN) (hz : (pricedSix Q Z).NN)
    (ha : 0 ≤ a) (hab : a ≤ b) (da : 0 < 1-a*chosen.x) (db : 0 < 1-b*chosen.x)
    (ea : 0 < responseDen Q Z a) (eb : 0 < responseDen Q Z b) :
    phiAt s t Q Z a + (b-a)*(pricedSix Q Z).val/((1-a*chosen.x)*(1-b*chosen.x)) ≤
      phiAt s t Q Z b := by
  have hd := div_pos db da
  have dle : responseDen Q Z b ≤ (1-b*chosen.x)/(1-a*chosen.x)*responseDen Q Z a := by
    rw [div_mul_eq_mul_div,le_div_iff₀ da]
    have z : 0 ≤ chosen.x*Q.empty+Z.empty := hz.e
    unfold responseDen
    linarith only [mul_nonneg (sub_nonneg.mpr hab) z]
  have e := scaled_pair (z := Z.empty) ha hab da hq.e hz.e
  have j := scaled_pair (z := Z.single) ha hab da hq.j hz.j
  have ln := (e.mul hd ht.le le_rfl).add (scaled_pair (z := Z.l) ha hab da hq.l hz.l)
  have l : 0 ≤ responseLast t Q Z a ∧ responseLast t Q Z a ≤ responseLast t Q Z b :=
    ln.divide ea eb dle
  have l0 := add_nonneg l.1 ht.le
  have ll := add_le_add l.2 (le_refl t)
  have ty := mul_pos ht (show 0 < chosen.y by norm_num [y,chosen])
  have tr := ((e.mul hd (mul_nonneg ty.le l0) (mul_le_mul_of_nonneg_left ll ty.le)).add
    (scaled_pair (z := Z.tree) ha hab da hq.tr hz.tr)).divide ea eb dle
  have two := (((e.mul hd (mul_nonneg ht.le l0) (mul_le_mul_of_nonneg_left ll ht.le)).add
    (j.mul hd l0 ll)).add (scaled_pair (z := Z.ll) ha hab da hq.ll hz.ll)).divide ea eb dle
  have val : (Q.val+b*Z.val)/(1-b*chosen.x) = (Q.val+a*Z.val)/(1-a*chosen.x) +
      (b-a)*(pricedSix Q Z).val/((1-a*chosen.x)*(1-b*chosen.x)) := by
    simp only [pricedSix,Six.scale,Six.plus]
    rw [add_comm ((Q.val+a*Z.val)/(1-a*chosen.x)), ← sub_eq_iff_eq_add,
      div_sub_div _ _ db.ne' da.ne',mul_comm (1-b*chosen.x) (1-a*chosen.x)]
    congr 1
    ring
  obtain ⟨dl,dt,dll⟩ := J_coeffs_pos ht hs
  simp only [phiAt,J,responseVec,val]
  linarith only [mul_le_mul_of_nonneg_left l.2 dl.le,mul_le_mul_of_nonneg_left tr.2 dt.le,
    mul_le_mul_of_nonneg_left two.2 dll.le]

theorem response_monotone (ht : 0 < t) (hs : 0 ≤ s) (hq : Q.NN) (hz : (pricedSix Q Z).NN) :
    MonotoneOn (phiAt s t Q Z)
      {r | 0 ≤ r ∧ 0 < 1-r*chosen.x ∧ 0 < responseDen Q Z r} := by
  intro a ha b hb le
  exact (le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr le) hz.v)
    (mul_pos ha.2.1 hb.2.1).le)).trans
    (response_increment ht hs hq hz ha.1 le ha.2.1 hb.2.1 ha.2.2 hb.2.2)

theorem frozen_interval_pivots {l : ℝ} (ht : 0 < t) (hu : t ≤ 1/5)
    (hr : r ≤ 1) (i : Option ℕ) (S : ℝ → Set ℝ) :
    ∀ s ∈ Icc l r, ∀ y ∈ S s, (frozenBlock i (s,t,y)).Pivots :=
  fun _ hs y _ ↦ offSite_pivots ht hu (hs.2.trans hr) y i

theorem Turn.offsite_client (h : Turn T Y w D) (small : p (T w) < w)
    (nz : ∀ i, (frozenBlock i (w,T w,Y w)).divisor w ≠ 0) :
    OffSite w (T w) (Y w) ∧ ∀ i, (frozenBlock i (w,T w,Y w)).Pivots := by
  have o := offSite_of_divisors h.size_pos h.upper h.small small nz
  exact ⟨o,o.pivots⟩

/-- The high endpoint test needs no low test, root, isolation or slope. -/
theorem Turn.high_client (h : Turn T Y w D) (small : p (T w) < w)
    (nz : ∀ i, (frozenBlock i (w,T w,Y w)).divisor w ≠ 0)
    (hr : r ∈ Ioo 0 w) (S : Set ℝ)
    (safe : ∀ y ∈ Icc (baseValue (T w)) (Y w), safeAt r (T w) y)
    (trap : ∀ y ∈ Icc (baseValue (T w)) (Y w),
      vertical r (T w) (baseValue (T w)) y = 0 → y ∈ S)
    (high : ∀ y ∈ S, 0 < divAt8 none (T w) (r,y)) :
    ∃ s ∈ Ioo (p (T w)) r, (siteBlock (some 0) (T w) s).Pivots ∧
      siteDiv (some 0) (T w) s = 0 := by
  have o := (h.offsite_client small nz).1
  have m := h.strip_range (Ioo_subset_Icc_self hr)
  have u := safe _ m
  apply h.promoted_site_of_pos o hr
  rw [(h.marker_divisor o hr u none).self_of_nhds]
  exact high _ (trap _ m (h.vertical_zero hr u))

theorem Turn.substitution_bounds (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) :
    T w ≤ sitePhi (T w) s 0 ∧
    sitePhi (T w) s 0 - sitePhi (T w) s (T w*pureValue s (T w)) ≤ -siteFloor (T w) := by
  obtain ⟨lo,g⟩ := h.phi_order o hs
  exact ⟨lo,by linarith only [g,(h.site_order o hs 0).2.1]⟩

theorem Turn.at_both_sites (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hr : r ∈ Ioo 0 w) (hz : siteDiv none (T w) r = 0) :
    ∃ s ∈ Ioo (p (T w)) r, siteDiv (some 0) (T w) s = 0 ∧
      redDiv (T w) s ≠ 0 ∧ siteDiv none (T w) s ≠ 0 ∧
      redDiv (T w) r ≠ 0 ∧ siteDiv (some 0) (T w) r ≠ 0 := by
  obtain ⟨s,hs,_,eq,lo,hi,_⟩ := h.earlier_anchor o hr hz
  have a := h.site_upper_red o hr none
  have b := h.site_strict o hr 0
  exact ⟨s,hs,eq,(h.size_pos.trans_le lo).ne',
    (hi.trans_lt (neg_neg_of_pos (siteFloor_pos h.size_pos h.upper))).ne,
    (show 0 < redDiv (T w) r by linarith only [a,hz,h.size_pos]).ne',
    (hz.symm.trans_lt b).ne'⟩

/-- The unpriced correction is genuinely negative, even at the left boundary. -/
theorem negative_correction (ht : 0 < t) (s : ℝ) : (siteZ t s).empty < 0 := by
  change t*(lastSix s t).empty < 0
  rw [last_empty]
  apply mul_neg_of_pos_of_neg ht
  norm_num [lastEmpty,chosen,y,c,d]
  linarith [sq_nonneg t]

theorem smaller_empty_coeff (ht : 0 < t) (hr : 0 < r) (s : ℝ) :
    (siteQ t s).empty + r*(siteZ t s).empty < (siteQ t s).empty :=
  add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hr (negative_correction ht s))

theorem wrong_val_numerator (ht : 0 < t) (hu : t ≤ 1/5) (hs : s ∈ Ioc 0 1) (b : ℝ) :
    (frozenBlock none (s,t,b)).valDen ≠ (1-k t*s)/((1+p t)*(1-k t*s)) := by
  have e : (frozenBlock none (s,t,b)).valDen =
      (1-k t*s*(1+p t))/((1+p t)*(1-k t*s)) := (frozen_forms ht hu hs.2 b none).1.2.1
  rw [e]
  have hp := (p_bounds ht hu).1
  have hd := k_bound ht.le hu hs.2
  intro eq
  have v := (div_left_inj₀ (show (1+p t)*(1-k t*s) ≠ 0 by positivity)).mp eq
  linarith only [v,mul_pos (mul_pos (k_pos_small ht hu) hs.1) hp]

end
end Domino.Motif.Eight
