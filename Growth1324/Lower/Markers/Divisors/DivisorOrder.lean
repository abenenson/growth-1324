module

public import Growth1324.Lower.Markers.Divisors.LastTreeVector

/-! # Positive separation of the two site divisors and the red root -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Set
noncomputable section

variable {T Y : ℝ → ℝ} {w D t s r : ℝ}

def siteGap (t s : ℝ) :=
  t*pureValue s t*(pricedSix (siteQ t s) (siteZ t s)).val / (1-t*pureValue s t*chosen.x)

def siteFloor (t : ℝ) := t^2*u t*(chosen.x+chosen.j)

theorem small_u_pos (ht : 0 < t) (hu : t ≤ 1/5) : 0 < u t :=
  div_pos (v_bounds ht.le hu).1 (add_pos one_pos (p_bounds ht hu).1)

theorem siteFloor_pos (ht : 0 < t) (hu : t ≤ 1/5) : 0 < siteFloor t :=
  mul_pos (mul_pos (sq_pos_of_pos ht) (small_u_pos ht hu)) (by norm_num [chosen])

theorem pure_ge_u (ht : 0 < t) (hu : t ≤ 1/5) (hs : s ∈ Icc 0 1) : u t ≤ pureValue s t :=
  (le_div_iff₀ (k_bound ht.le hu hs.2)).mpr (mul_le_of_le_one_right
    (small_u_pos ht hu).le (sub_le_self _ (mul_nonneg (k_pos_small ht hu).le hs.1)))

theorem Turn.site_gap (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Ioo 0 w) :
    siteFloor (T w) ≤ (T w)^2*pureValue s (T w)*(chosen.x+chosen.j) ∧
    (T w)^2*pureValue s (T w)*(chosen.x+chosen.j) ≤ siteGap (T w) s := by
  have ht := h.size_pos
  have sm := hs.2.le.trans h.small
  have hp := pure_ge_u ht h.upper (show s ∈ Icc 0 1 from ⟨hs.1.le,sm⟩)
  have xj : 0 < chosen.x+chosen.j := by norm_num [chosen]
  have hr := mul_pos ht ((small_u_pos ht h.upper).trans_le hp)
  have hd : 0 < 1-T w*pureValue s (T w)*chosen.x := (h.site_forms o sm none).2.2.1
  refine ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) xj.le,?_⟩
  rw [siteGap,le_div_iff₀ hd]
  calc
    _ ≤ (T w)^2*pureValue s (T w)*(chosen.x+chosen.j) :=
      mul_le_of_le_one_right ((siteFloor_pos ht h.upper).le.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) xj.le))
        (sub_le_self _ (mul_pos hr x_pos).le)
    _ = T w*pureValue s (T w)*(T w*(chosen.x+chosen.j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.priced_pos o hs).2 hr.le

theorem Turn.phi_order (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hs : s ∈ Ioo 0 w) :
    T w ≤ sitePhi (T w) s 0 ∧
    sitePhi (T w) s 0 + siteGap (T w) s ≤ sitePhi (T w) s (T w*pureValue s (T w)) := by
  have sm := hs.2.le.trans h.small
  have ht := h.size_pos
  have hr := mul_pos ht ((small_u_pos ht h.upper).trans_le
    (pure_ge_u ht h.upper (show s ∈ Icc 0 1 from ⟨hs.1.le,sm⟩)))
  have e : 0 < 1-(siteQ (T w) s).empty := by
    change 0 < 1-T w*(six blueCount chosen.blue s (T w)).empty
    rw [h.blue_empty o s]
    exact div_pos (add_pos one_pos (p_bounds ht h.upper).1) (v_bounds ht.le h.upper).1
  have m := (h.site_forms o sm none).2
  have a := h.siteQ_pos o hs
  have b := unit_response_mono ht hs.1.le a.1 (h.priced_pos o hs).1 hr.le m.2.1 e m.2.2
  exact ⟨a.2.trans b.1,b.2⟩

theorem Turn.site_order (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (d : ℕ) :
    0 < siteFloor (T w) ∧ siteFloor (T w) ≤ siteGap (T w) s ∧
    siteDiv none (T w) s + siteGap (T w) s ≤ siteDiv (some d) (T w) s ∧
    siteDiv (some d) (T w) s ≤ redDiv (T w) s - T w := by
  have g := h.site_gap o hs
  obtain ⟨a,b⟩ := h.phi_order o hs
  rw [response_none,response_some]
  exact ⟨siteFloor_pos h.size_pos h.upper,g.1.trans g.2,by linarith only [b],by linarith only [a]⟩

theorem Turn.site_strict (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (d : ℕ) : siteDiv none (T w) s < siteDiv (some d) (T w) s := by
  obtain ⟨a,b,c,_⟩ := h.site_order o hs d
  exact (lt_add_of_pos_right _ (a.trans_le b)).trans_le c

theorem Turn.site_upper_red (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (i : Option ℕ) : siteDiv i (T w) s ≤ redDiv (T w) s - T w := by
  cases i with
  | none => exact (h.site_strict o hs 0).le.trans (h.site_order o hs 0).2.2.2
  | some d => exact (h.site_order o hs d).2.2.2

theorem Turn.below_red (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (hle : s ≤ p (T w)) (i : Option ℕ) : siteDiv i (T w) s ≤ -T w := by
  have k' := k_bound h.size_pos.le h.upper (hs.2.le.trans h.small)
  have f : s*redDiv (T w) s*v (T w) = (s-p (T w))*(1-k (T w)*s) :=
    Domino.Motif.Eight.factor h.size_pos.le h.upper hs.1.ne'
  have hn : redDiv (T w) s ≤ 0 := by
    by_contra! hp
    exact (mul_pos (mul_pos hs.1 hp) (v_bounds h.size_pos.le h.upper).1).not_ge
      (f.trans_le (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) k'.le))
  linarith only [hn,h.site_upper_red o hs i]

theorem Turn.site_above_red (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) {i : Option ℕ} (hz : 0 ≤ siteDiv i (T w) s) :
    p (T w) < s ∧ p (T w)*v (T w)*T w ≤ s-p (T w) := by
  have hp : p (T w) < s := by
    by_contra! le
    exact (neg_neg_of_pos h.size_pos).not_ge (hz.trans (h.below_red o hs le i))
  have hd : T w ≤ redDiv (T w) s := by linarith only [hz,h.site_upper_red o hs i]
  refine ⟨hp,?_⟩
  calc
    _ = p (T w)*T w*v (T w) := by ring
    _ ≤ s*redDiv (T w) s*v (T w) := mul_le_mul_of_nonneg_right
      (mul_le_mul hp.le hd h.size_pos.le hs.1.le) (v_bounds h.size_pos.le h.upper).1.le
    _ = (s-p (T w))*(1-k (T w)*s) := Domino.Motif.Eight.factor h.size_pos.le h.upper hs.1.ne'
    _ ≤ _ := mul_le_of_le_one_right (sub_nonneg.mpr hp.le)
      (sub_le_self _ (mul_pos (k_pos_small h.size_pos h.upper) hs.1).le)

theorem Turn.sites_disjoint (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) {d : ℕ} (ha : siteDiv (some d) (T w) s = 0)
    (hb : siteDiv none (T w) r = 0) : s ≠ r := by
  rintro rfl
  exact (h.site_strict o hs d).ne (hb.trans ha.symm)

end
end Domino.Motif.Eight
