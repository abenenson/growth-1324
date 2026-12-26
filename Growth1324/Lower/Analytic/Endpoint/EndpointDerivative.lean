module

public import Growth1324.Lower.Analytic.Endpoint.PromotedLabelModel

/-! # The endpoint derivative of the signed eight-price response -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


open Finset

variable {T Y : ℝ → ℝ} {w D : ℝ} {m : Menu} (f : Frozen m) (b : ℝ)

def frozenEvents (z : Point) : Events
  | false, u, d => pack (exactModel z (some d) u).K
  | true, u, d => pack (promotedV z d u)

def frozenDirect (z : Point) := mix f (frozenEvents z) + knownPart f b z

def frozenResponse (z : Point) := responseMap (z,frozenDirect f b z)

/-- Size and all zero-marker anchors stay fixed along the tangent line. -/
def endpointSlope (w t y D : ℝ) :=
  deriv (frozenResponse f b ∘ tangent w t y D) w

theorem Turn.event_pair (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    (c : Bool) (u : Forest) (hu : u ≠ nil) (d : ℕ) :
    Tracks w (fun x ↦ parentValues x (T x) c u d)
      (fun x ↦ frozenEvents (tangent w (T w) (Y w) D x) c u d) := by
  cases c with
  | false => exact (h.exact_model o (some d) u).2.2
  | true => exact h.promoted_v o d u hu

theorem Tracks.smul_const_left {F G : ℝ → Packed} (h : Tracks w F G) (c : ℝ) :
    Tracks w (fun x ↦ c • F x) (fun x ↦ c • G x) := by
  exact h.map (P := fun z ↦ c • z) (by fun_prop)

theorem Turn.mix_pair (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    Tracks w (fun x ↦ mix f (parentValues x (T x)))
      (fun x ↦ mix f (frozenEvents (tangent w (T w) (Y w) D x))) := by
  unfold mix
  refine Tracks.sum fun d _ ↦ Tracks.sum fun u hu ↦ ?_
  have e : u ≠ nil := (mem_erase.mp hu).1
  exact ((h.event_pair o true u e d).smul_const_left _).add
    ((h.event_pair o false u e d).smul_const_left _)

theorem Turn.direct_pair (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    Tracks w (fun x ↦ pack (directSix f b x (T x)))
      (fun x ↦ frozenDirect f b (tangent w (T w) (Y w) D x)) := by
  have k := known_smooth f b (z := (w,T w,Y w)) h.small h.size_pos.le h.upper h.safe
  have e := h.tracks.map (P := knownPart f b)
    (by rw [tangent_center]; exact k.differentiableAt (by norm_num))
  refine ((h.mix_pair f o).add e).congr ?_
  filter_upwards [h.split_direct f b,h.near] with x a l
  rw [a,h.regular.sibling_mix f l.1 l.1.1.le le_rfl]

theorem Turn.response_pair (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    Tracks w (fun x ↦ response f b (T x))
      (frozenResponse f b ∘ tangent w (T w) (Y w) D) := by
  have cp := (small_cont h.size_pos h.upper).tendsto.comp h.flat.continuousWithinAt.tendsto
  have l := cp.eventually_lt (tendsto_id.mono_left nhdsWithin_le_nhds) o.small
  refine ((h.tracks.pair (h.direct_pair f b o)).map (P := responseMap) ?_).congr ?_
  · rw [tangent_center]
    exact (response_smooth h.pos h.small h.size_pos h.upper h.safe).differentiableAt one_ne_zero
  filter_upwards [h.near,l] with x a hp
  exact (h.map_response f b a.1 a.2.2 hp.le).symm

/-- The right endpoint `w` is defined by the frozen model, since the marked
sum is only needed strictly inside the interval. -/
def extendedResponse (T : ℝ → ℝ) (w y : ℝ) :=
  Function.update (fun x ↦ response f b (T x)) w (frozenResponse f b (w,T w,y))

theorem extended_eval (T : ℝ → ℝ) (w y : ℝ) :
    extendedResponse f b T w y =ᶠ[𝓝[<] w] (fun x ↦ response f b (T x)) := by
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact Function.update_of_ne (show x < w from hx).ne _ _

/-- No event derivative, anchor derivative, marked boundary sum or
agreement of a numerical branch with a formal series occurs as a premise. -/
theorem Turn.endpoint_deriv (h : Turn T Y w D) (o : OffSite w (T w) (Y w)) :
    HasDerivWithinAt (extendedResponse f b T w (Y w))
      (endpointSlope f b w (T w) (Y w) D) (Iio w) w := by
  obtain ⟨L,d,e,u,l,r⟩ := h.response_pair f b o
  rw [endpointSlope,r.deriv]
  refine l.congr_of_eventuallyEq ((extended_eval f b T w (Y w)).trans e) ?_
  rw [u,Function.comp_apply,tangent_center,extendedResponse,Function.update_self]

/-- At an off-site turn with `0 < z` and `b < f.baseline z (T w)`, the remaining strict test is positivity of the
slope of the explicit model with the zero-marker sums held constant. -/
theorem Turn.heavy_frozen (h : Turn T Y w D) (o : OffSite w (T w) (Y w))
    {z : ℝ} (hz : 0 < z) (hb : b < f.baseline z (T w))
    (pos : 0 < endpointSlope f b w (T w) (Y w) D) : ¬ f.Small z := by
  exact h.regular.heavy_response f b h.pos h.flat h.upper o.small hz hb _
    (extended_eval f b T w (Y w)) (h.endpoint_deriv f b o) pos

end
end Domino.Motif.Eight
