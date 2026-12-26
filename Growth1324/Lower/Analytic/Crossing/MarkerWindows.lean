module

public import Growth1324.Lower.Analytic.Crossing.SiteTest
public import Growth1324.Lower.Analytic.Crossing.RedRootBounds

/-! # Separated marker windows for the two feedback cases -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

def vLeft : ℝ := (325998048480271091069838331845826287580830 - 10000000000000000000670) / 10^42
def vRight : ℝ := (325998048480271091069838331845826287580830 + 10000000000000000000670) / 10^42
def uLeft : ℝ := (372885711348898356206533372713945048571380 - 10000000000000000000717) / 10^42
def uRight : ℝ := (372885711348898356206533372713945048571380 + 10000000000000000000717) / 10^42

theorem site_windows {t : ℝ} (ht : t ∈ turnSizes) :
    p t < vLeft ∧ 0 < vLeft ∧ vLeft < vRight ∧ vRight < uLeft ∧
      uLeft < uRight ∧ uRight < 2/5 := by
  refine ⟨(red_bracket ht).1.2.trans ?_,?_⟩ <;> norm_num [vLeft,vRight,uLeft,uRight]

variable {T Y : ℝ → ℝ} {w D : ℝ} {V U : ℝ → Set ℝ}

theorem Turn.separate (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (hw : 2/5 ≤ w) (ht : T w ∈ turnSizes)
    (bv : SiteBox (some 0) vLeft vRight (T w)
      (Y w + kernel8 (w,T w,Y w) / chosen.cs w (T w)) (Y w) V)
    (bu : SiteBox none uLeft uRight (T w)
      (Y w + kernel8 (w,T w,Y w) / chosen.cs w (T w)) (Y w) U) :
    ∃ v u, p (T w) < v ∧ v < u ∧ u < w ∧
      site8 (some 0) (T w) vLeft vRight v ∧ markerValue (T w) v ∈ V v ∧
      site8 none (T w) uLeft uRight u ∧ markerValue (T w) u ∈ U u := by
  obtain ⟨pv,zv,vr,vu,ur,uw⟩ := site_windows ht
  have b := uw.trans_le hw
  obtain ⟨v,hv,yv⟩ := h.box_site o zv vr.le (vu.trans (ur.trans b)) bv
  obtain ⟨u,hu,yu⟩ := h.box_site o (zv.trans (vr.trans vu)) ur.le b bu
  exact ⟨v,u,pv.trans hv.1.1,hv.1.2.trans (vu.trans hu.1.1),hu.1.2.trans b,hv,yv,hu,yu⟩

end
end Domino.Motif.Eight
