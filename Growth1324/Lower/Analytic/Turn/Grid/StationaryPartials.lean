module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Growth1324.Lower.Analytic.Turn.Grid.RadicalPivot

/-! # The four stationary partials in terms of the compact real kernel -/
@[expose] public section
namespace Domino.Motif.Eight.Short
open Station Filter Topology
noncomputable section
set_option maxHeartbeats 500000

variable {x : Point}

theorem originalAnalytic (h : x ∈ rect) : AnalyticAt ℝ kernel8 x := by
  have s : AnalyticAt ℝ S x := ds.analyticAt _
  have t : AnalyticAt ℝ T x := dt'.analyticAt _
  have z : AnalyticAt ℝ Y x := dy.analyticAt _
  have e : kernel8 = fun y ↦ 1-Y y + T y*Y y + T y*chosen.ell*S y*Y y + remainder y :=
    funext decompose
  rw [e]
  exact (((analyticAt_const.sub z).add (t.mul z)).add
    (((t.mul analyticAt_const).mul s).mul z)).add (ordered_remainder.base.an x h)

theorem explicitAnalytic (h : x ∈ region) : AnalyticAt ℝ explicitK x := by
  exact (originalAnalytic (region_rect h)).congr (explicitGerm h)

theorem scalarGerms (h : x ∈ region) :
    (deriv v =ᶠ[𝓝 (T x)] dv) ∧ (deriv u =ᶠ[𝓝 (T x)] du) ∧
    (deriv k =ᶠ[𝓝 (T x)] dk) := by
  have o : Set.Ioo (17/100) (9/50) ∈ 𝓝 (T x) := isOpen_Ioo.mem_nhds h.2.1
  have a : ∀ᶠ t in 𝓝 (T x), t ∈ times := by
    filter_upwards [o] with t ht
    exact ⟨le_trans (by norm_num) ht.1.le,ht.2.le⟩
  exact ⟨a.mono fun _ ht ↦ (v_deriv ht).deriv,a.mono fun _ ht ↦ (u_deriv ht).deriv,
    a.mono fun _ ht ↦ (k_deriv ht).deriv⟩

theorem scalarAnalytic (h : x ∈ region) :
    AnalyticAt ℝ dv (T x) ∧ AnalyticAt ℝ du (T x) ∧ AnalyticAt ℝ dk (T x) := by
  have a := time_mem (region_rect h)
  obtain ⟨r,s,t⟩ := scalarGerms h
  exact ⟨(root_an a).deriv.congr r,(red_u.an _ a).deriv.congr s,(red_k.an _ a).deriv.congr t⟩
/-- Near each point of `region`, both original stationary residuals agree with those computed from `explicitK`. -/
theorem equations (h : x ∈ region) :
    (F =ᶠ[𝓝 x] firstEq explicitK) ∧ (G =ᶠ[𝓝 x] secondEq explicitK) := by
  have e := explicitGerm h
  constructor
  · filter_upwards [Pilot.part_congr false e] with y hy
    change partialA kernel8 y = partialA explicitK y at hy
    rw [F,firstEq,hy,firstEq]
  filter_upwards [e,Pilot.part_congr true e] with y hv hy
  change partialS kernel8 y = partialS explicitK y at hy
  rw [G,secondEq,hv,hy,secondEq]

theorem firstPartials (h : x ∈ region) :
    part true F x = chosen.x*T x + part false explicitK x +
      S x * part true (part false explicitK) x ∧
    part false F x = S x * part false (part false explicitK) x := by
  have s : HasFDerivAt S ds x := ds.hasFDerivAt
  have t : HasFDerivAt T dt' x := dt'.hasFDerivAt
  have a : DifferentiableAt ℝ (partialA explicitK) x :=
    (partial_smooth (explicitAnalytic h).contDiffAt (0,0,1)).differentiableAt (by norm_num)
  have d := ((t.const_mul chosen.x).mul (s.const_add 1)).add (s.mul a.hasFDerivAt)
  change _ = chosen.x*T x + partialA explicitK x + S x * part true (partialA explicitK) x ∧
    _ = S x * part false (partialA explicitK) x
  unfold part
  erw [(equations h).1.fderiv_eq,d.fderiv]
  simp [ds,dt']
  ring

theorem secondPartials (h : x ∈ region) :
    part true G x = 2*(1+S x)*part true explicitK x +
      S x*(1+S x)*part true (part true explicitK) x ∧
    part false G x = part false explicitK x +
      S x*(1+S x)*part false (part true explicitK) x := by
  have s : HasFDerivAt S ds x := ds.hasFDerivAt
  have kx := explicitAnalytic h
  have a : DifferentiableAt ℝ (partialS explicitK) x :=
    (partial_smooth kx.contDiffAt (1,0,0)).differentiableAt (by norm_num)
  have d := kx.differentiableAt.hasFDerivAt.add
    ((s.mul (s.const_add 1)).mul a.hasFDerivAt)
  change _ = 2*(1+S x)*partialS explicitK x + S x*(1+S x)*part true (partialS explicitK) x ∧
    _ = partialA explicitK x + S x*(1+S x)*part false (partialS explicitK) x
  unfold part
  erw [(equations h).2.fderiv_eq,d.fderiv]
  simp [ds,partialS,partialA]
  ring

/-- Symmetry is a consequence of analyticity. The ordered germ transfers
were proved separately and do not depend on this result. -/
theorem mixed (h : x ∈ region) (i j : Bool) :
    part j (part i explicitK) x = part i (part j explicitK) x := by
  have a := explicitAnalytic h
  have d := a.fderiv.differentiableAt
  have e := a.contDiffAt.isSymmSndFDerivAt_of_omega
  unfold part
  rw [fderiv_clm_apply d (differentiableAt_const _),fderiv_clm_apply d (differentiableAt_const _)]
  simp
  exact e _ _

theorem wrongPivot {t : ℝ} (h : t ∈ times) :
    chosen.U t - 2*beta t*v t ≠ -rho t := by
  rw [pivot h]
  linarith only [(redPositive h).2.1]

end
end Domino.Motif.Eight.Short
