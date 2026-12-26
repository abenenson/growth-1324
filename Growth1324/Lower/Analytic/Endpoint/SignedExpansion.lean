module

public import Growth1324.Lower.Analytic.Endpoint.SourceForm

/-! # Signed event expansion at the physical turn -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

open Finset
variable {m : Menu} (f : Frozen m) (b : ℝ)
variable {T Y : ℝ → ℝ} {w D : ℝ}

/-- Scalar contribution made by one exact or promoted event along the tangent. -/
def itemAlong (L : ℝ → Point) (c : Bool) (u : Forest) (d : ℕ) (x : ℝ) :=
  responseMap (L x,frozenEvents (L x) c u d)

def knownAlong (L : ℝ → Point) (x : ℝ) := responseMap (L x,knownPart f b (L x))

def signedRows (V : Bool → Forest → ℕ → ℝ) :=
  ∑ d ∈ range 5, ∑ u ∈ (f.rates d).support,
    ((f.rates d).toll u * V true u d + (f.rates d).adjust u * V false u d)

theorem frozen_expand {z : Point} (hs : 0 < z.1) (sm : z.1 ≤ 1) (lo : 0 < z.2.1)
    (hi : z.2.1 ≤ 1/5) (safe : safeAt z.1 z.2.1 z.2.2) :
    frozenResponse f b z =
      signedRows f (fun c u d ↦ responseMap (z,frozenEvents z c u d)) +
        responseMap (z,knownPart f b z) := by
  unfold frozenResponse frozenDirect mix signedRows
  simp only [← sourceForm_apply hs sm lo hi safe,map_add,map_sum,map_smul,smul_eq_mul]

theorem Turn.along_diff (h : Turn T Y w D) {P : ℝ → Packed}
    (hp : DifferentiableAt ℝ P w) :
    DifferentiableAt ℝ (fun x ↦ responseMap (tangent w (T w) (Y w) D x,P x)) w := by
  have l : DifferentiableAt ℝ (tangent w (T w) (Y w) D) w := by unfold tangent; fun_prop
  have g := l.prodMk hp
  have j : DifferentiableAt ℝ responseMap (tangent w (T w) (Y w) D w,P w) := by
    rw [tangent_center]
    exact (response_smooth (x := ((w,T w,Y w),P w)) h.pos h.small h.size_pos h.upper
      h.safe).differentiableAt one_ne_zero
  exact j.comp w g

/-- Expand the derivative against the actual finite support, retaining both signs. -/
theorem Turn.signed_slope (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) (hw : w < 1) :
    let L := tangent w (T w) (Y w) D
    endpointSlope f b w (T w) (Y w) D =
      signedRows f (fun c u d ↦ deriv (itemAlong L c u d) w) + deriv (knownAlong f b L) w := by
  let L := tangent w (T w) (Y w) D
  have l : DifferentiableAt ℝ L w := by unfold L tangent; fun_prop
  have near := (kernel8_smooth (x := (w,T w,Y w)) h.small h.size_pos.le h.upper h.safe).2
  have toL : Tendsto L (𝓝 w) (𝓝 (w,T w,Y w)) := by
    simpa only [L,tangent_center] using l.continuousAt.tendsto
  have eq : frozenResponse f b ∘ L =ᶠ[𝓝 w] fun x ↦
      signedRows f (fun c u d ↦ itemAlong L c u d x) + knownAlong f b L x := by
    filter_upwards [toL.eventually near,lt_mem_nhds h.pos,gt_mem_nhds hw] with x a p q
    exact frozen_expand f b (z := L x) p (show x < 1 from q).le h.size_pos h.upper a
  have it (c : Bool) (u : Forest) (hu : u ≠ nil) (d : ℕ) :
      DifferentiableAt ℝ (itemAlong L c u d) w := by
    obtain ⟨_,_,_,_,_,e⟩ := h.event_pair o c u hu d
    exact h.along_diff e.differentiableAt
  have kn : DifferentiableAt ℝ (knownAlong f b L) w := by
    apply h.along_diff (P := knownPart f b ∘ L)
    apply DifferentiableAt.comp w _ l
    rw [show L w = (w,T w,Y w) from tangent_center _ _ _ _]
    exact (known_smooth f b (z := (w,T w,Y w)) h.small h.size_pos.le h.upper
      h.safe).differentiableAt (by norm_num)
  rw [endpointSlope,eq.deriv_eq]
  apply HasDerivAt.deriv
  refine HasDerivAt.add ?_ kn.hasDerivAt
  unfold signedRows
  refine HasDerivAt.fun_sum fun d _ ↦ HasDerivAt.fun_sum fun u hu ↦ ?_
  have ne : u ≠ nil := (mem_erase.mp hu).1
  exact ((it true u ne d).hasDerivAt.const_mul _).add
    ((it false u ne d).hasDerivAt.const_mul _)

end
end Domino.Motif.Eight
