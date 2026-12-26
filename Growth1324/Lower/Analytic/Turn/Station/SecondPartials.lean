module

public import Growth1324.Lower.Analytic.Turn.Station.Ordered.Coordinates
public import Growth1324.Lower.Analytic.Turn.Station.Ordered.PositiveElimination

/-! # Stationary comparison from second ordered partials alone -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


/-- The marker differential. -/
def ds : Point →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
/-- The size differential. -/
def dt' : Point →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
/-- The vertical differential. -/
def dy : Point →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

variable {x : Point}

theorem ell_lower : 7/10 < chosen.ell := by
  norm_num [ell,chosen]

/-- Only the first partials of the remainder occur in the stationary equations. -/
theorem kernel_grad (h : DifferentiableAt ℝ remainder x) :
    partialS kernel8 x = T x*chosen.ell*Y x + part true remainder x ∧
    partialA kernel8 x = -1 + T x + T x*chosen.ell*S x + part false remainder x := by
  have s : HasFDerivAt S ds x := ds.hasFDerivAt
  have t : HasFDerivAt T dt' x := dt'.hasFDerivAt
  have z : HasFDerivAt Y dy x := dy.hasFDerivAt
  have k := (((z.const_sub 1).add (t.mul z)).add
    (((t.mul_const chosen.ell).mul s).mul z)).add h.hasFDerivAt
  have e : kernel8 = fun y ↦ 1-Y y + T y*Y y + T y*chosen.ell*S y*Y y + remainder y :=
    funext decompose
  unfold partialS partialA part
  erw [e,k.fderiv]
  simp [ds,dt',dy]
  ring

/-- Remove the explicit marker curvature and the time lower bound. -/
def extraF (x : Point) :=
  F x + S x - T x*chosen.ell*S x*S x - chosen.x*T x

/-- Isolate the direct time times value contribution. -/
def extraG (x : Point) := G x + Y x - T x*Y x
/-- Ordering the remainder through order two orders both corrected residuals through order one. -/
theorem Ordered.extra (h : Ordered 2 remainder) :
    Ordered 1 extraF ∧ Ordered 1 extraG := by
  have t := size_ord (n := 1)
  have s := marker_ord (n := 1)
  have z := value_ord (n := 1)
  have k := t.mul (ordered_const (c := chosen.ell) (by linarith [ell_lower]))
  have one := ordered_const (n := 1) (c := 1) zero_le_one
  constructor
  · refine ((((ordered_const x_pos.le).mul t).mul s).add
      (s.mul (t.add (h.2 false)))).transfer ?_
    intro x hx
    filter_upwards [(h.base.an x hx).eventually_analyticAt] with y a
    unfold extraF F firstEq
    rw [(kernel_grad a.differentiableAt).2]
    unfold S T
    ring
  refine (((one.add ((k.mul s).mul z)).add h.lower).add
    ((s.mul (one.add s)).mul ((k.mul z).add (h.2 true)))).transfer ?_
  intro x hx
  filter_upwards [(h.base.an x hx).eventually_analyticAt] with y a
  unfold extraG G secondEq
  rw [(kernel_grad a.differentiableAt).1,decompose]
  unfold S T Y
  ring

/-- Restore the direct time terms for fixed-time comparisons. -/
def upF (x : Point) := F x + S x - T x*chosen.ell*S x*S x
/-- Restore the direct time term in the second equation. -/
def upG (x : Point) := G x + Y x

theorem Ordered.up (h : Ordered 2 remainder) : Ordered 1 upF ∧ Ordered 1 upG := by
  constructor
  · refine (h.extra.1.add ((ordered_const x_pos.le).mul size_ord)).transfer ?_
    intro x _
    filter_upwards with y
    exact sub_add_cancel _ _
  refine (h.extra.2.add (size_ord.mul value_ord)).transfer ?_
  intro x _
  filter_upwards with y
  exact sub_add_cancel _ _

/-- The two corrected equations give the full analytic stationary germ. -/
theorem Ordered.station (h : Ordered 2 remainder) (hx : x ∈ rect) :
    AnalyticAt ℝ F x ∧ AnalyticAt ℝ G x ∧ AnalyticAt ℝ (critical kernel8) x := by
  have s : AnalyticAt ℝ S x := ds.analyticAt _
  have t : AnalyticAt ℝ T x := dt'.analyticAt _
  have z : AnalyticAt ℝ Y x := dy.analyticAt _
  have a : AnalyticAt ℝ F x := by
    have e : F = fun y ↦ upF y + T y*chosen.ell*S y*S y - S y := by
      funext y
      unfold upF
      ring
    rw [e]
    exact ((h.up.1.base.an x hx).add (((t.mul analyticAt_const).mul s).mul s)).sub s
  have b : AnalyticAt ℝ G x := by
    have e : G = fun y ↦ upG y - Y y := funext fun _ ↦ (add_sub_cancel_right _ _).symm
    rw [e]
    exact (h.up.2.base.an x hx).sub z
  exact ⟨a,b,s.prod (a.prod b)⟩

end
end Domino.Motif.Eight.Station
