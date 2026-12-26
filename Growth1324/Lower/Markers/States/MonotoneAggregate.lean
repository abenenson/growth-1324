module

public import Growth1324.Lower.Markers.States.WeightedStates
public import Growth1324.Lower.Markers.States.StateBounds

/-! # Signed residual bounds using monotonicity of the aggregate -/
@[expose] public section
namespace Domino.Motif.Eight
open Weights Set
noncomputable section

variable {m : Menu} (f : Frozen m) {T Y : ℝ → ℝ} {w D s l r : ℝ}

/-- A source enclosure at another marker bounds the entire state sum
to its left. Positivity is needed only at the supplied right marker. -/
theorem Turn.state_from_right (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : 0 ≤ s) (le : s < r) (hr : r ∈ Ioo 0 w)
    (hi : 0 < siteDiv (some 0) (T w) r) {B : Six} {ε : ℝ}
    (src : |sourceError f r (T w) B| ≤ ε) :
    |stateSum f s (T w)| ≤ (readBeta r (T w) B + ε) / siteRatio r (T w) := by
  have p : 0 < siteRatio r (T w) := div_pos hi (h.site_cs_pos hr)
  rw [abs_of_nonneg (h.stateSum_nonneg f o ⟨hs,(le.trans hr.2).le⟩),le_div_iff₀ p,mul_comm]
  refine (mul_le_mul_of_nonneg_left (h.stateSum_mono f o hs le.le hr.2.le) p.le).trans ?_
  linarith only [h.two_errors f o hr B,(abs_le.mp src).1,h.betaV_nonneg f o]

theorem Turn.enclose_from_right (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hs : s ∈ Ioo 0 w) (le : s < r) (hr : r ∈ Ioo 0 w)
    (hi : 0 < siteDiv (some 0) (T w) r) {B C : Six} {ε η : ℝ}
    (src : |sourceError f s (T w) B| ≤ ε) (other : |sourceError f r (T w) C| ≤ η) :
    ErrorBounds f s (T w) B ε
      (|siteRatio s (T w)| * ((readBeta r (T w) C + η) / siteRatio r (T w))) :=
  h.enclose_state f o hs src (h.state_from_right f o hs.1.le le hr hi other)

/-- The signed terms can be bounded separately without a root existence
claim. The secant estimate uses source errors from both markers. -/
theorem Turn.secant_with_sources (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hl : l ∈ Ioo 0 w) (hr : r ∈ Ioo 0 w) (le : l ≤ r)
    (lo : siteDiv (some 0) (T w) l ≤ 0) (hi : 0 ≤ siteDiv (some 0) (T w) r)
    {B C : Six} {ε η : ℝ} (left : |sourceError f l (T w) B| ≤ ε)
    (right : |sourceError f r (T w) C| ≤ η) :
    betaV f (T w) ∈ Icc (readBeta l (T w) B - ε) (readBeta r (T w) C + η) ∧
    (siteRatio r (T w) - siteRatio l (T w)) * betaV f (T w) ≤
      siteRatio r (T w) * (readBeta l (T w) B + ε) -
      siteRatio l (T w) * (readBeta r (T w) C + η) := by
  have a : siteRatio l (T w) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg lo (h.site_cs_pos hl).le
  have b : 0 ≤ siteRatio r (T w) := div_nonneg hi (h.site_cs_pos hr).le
  have el := h.two_errors f o hl B
  have er := h.two_errors f o hr C
  obtain ⟨ll,lu⟩ := abs_le.mp left
  have rl := (abs_le.mp right).1
  constructor
  · constructor
    · linarith only [el,lu,mul_nonpos_of_nonpos_of_nonneg a
        (h.stateSum_nonneg f o (Ioo_subset_Icc_self hl))]
    · linarith only [er,rl,mul_nonneg b (h.stateSum_nonneg f o (Ioo_subset_Icc_self hr))]
  have k := mul_nonneg (mul_nonneg (neg_nonneg.mpr a) b)
    (sub_nonneg.mpr (h.stateSum_mono f o hl.1.le le hr.2.le))
  have u := mul_le_mul_of_nonneg_left ll b
  have v := mul_le_mul_of_nonneg_left rl (neg_nonneg.mpr a)
  linarith only [k,u,v,congrArg (fun x ↦ siteRatio r (T w) * x) el,
    congrArg (fun x ↦ siteRatio l (T w) * x) er]

end
end Domino.Motif.Eight
