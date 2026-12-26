module

public import Growth1324.Lower.Analytic.Turn.Grid.StationaryOutputs

/-! # Fixed-coordinate clock derivatives of marker slopes -/
@[expose] public section
namespace Domino.Motif.Eight.WideTime
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Filter Topology
variable {x : Point} {f g : Point → ℝ}

/-- Differentiate in time after transferring a full germ. -/
theorem timeCongr (e : f =ᶠ[𝓝 x] g) : timeD f x = timeD g x := by
  unfold timeD
  rw [e.fderiv_eq]

theorem timeAdd (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) :
    timeD (fun y ↦ f y + g y) x = timeD f x + timeD g x := by
  unfold timeD
  rw [fderiv_fun_add a b]
  rfl

theorem timeNeg (f : Point → ℝ) (x : Point) :
    timeD (fun y ↦ -f y) x = -timeD f x := by
  unfold timeD
  rw [fderiv_fun_neg]
  rfl

theorem timeMul (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x) :
    timeD (fun y ↦ f y * g y) x = timeD f x * g x + f x * timeD g x := by
  unfold timeD
  rw [fderiv_fun_mul a b]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem mixedAdd (a : AnalyticAt ℝ f x) (b : AnalyticAt ℝ g x) :
    timeD (part true (fun y ↦ f y + g y)) x =
      timeD (part true f) x + timeD (part true g) x := by
  have e : part true (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ part true f y + part true g y := by
    filter_upwards [a.eventually_analyticAt, b.eventually_analyticAt] with y c d
    exact Spatial.addOne c d true
  exact (timeCongr e).trans (timeAdd (Spatial.diffPart a true) (Spatial.diffPart b true))

/-- The two cross terms come from separate product factors. -/
theorem mixedMul (a : AnalyticAt ℝ f x) (b : AnalyticAt ℝ g x) :
    timeD (part true (fun y ↦ f y * g y)) x =
      (timeD (part true f) x * g x + f x * timeD (part true g) x) +
      (part true f x * timeD g x + timeD f x * part true g x) := by
  have e : part true (fun y ↦ f y * g y) =ᶠ[𝓝 x]
      fun y ↦ part true f y * g y + f y * part true g y := by
    filter_upwards [a.eventually_analyticAt, b.eventually_analyticAt] with y c d
    exact Spatial.mulOne c d true
  have c := Spatial.diffPart a true
  have d := Spatial.diffPart b true
  erw [timeCongr e, timeAdd (c.mul b.differentiableAt) (a.differentiableAt.mul d),
    timeMul c b.differentiableAt, timeMul a.differentiableAt d]
  ring

theorem timeDiv (a : AnalyticAt ℝ f x) (b : AnalyticAt ℝ g x) (p : 0 < g x) :
    timeD (fun y ↦ f y / g y) x = (timeD f x - f x / g x * timeD g x) / g x := by
  have e := timeCongr (Spatial.cancelNear f b p)
  erw [timeMul (a.div b p.ne').differentiableAt b.differentiableAt] at e
  rw [eq_div_iff p.ne']
  exact eq_sub_of_add_eq e

/-- Recover the mixed quotient from the product identity on a neighborhood. -/
theorem mixedDiv (a : AnalyticAt ℝ f x) (b : AnalyticAt ℝ g x) (p : 0 < g x) :
    let q := fun y ↦ f y / g y
    timeD (part true q) x =
      (timeD (part true f) x - q x * timeD (part true g) x -
        (part true q x * timeD g x + timeD q x * part true g x)) / g x := by
  have e := timeCongr (Pilot.part_congr true (Spatial.cancelNear f b p))
  erw [mixedMul (a.div b p.ne') b] at e
  dsimp only
  rw [eq_div_iff p.ne']
  rw [sub_right_comm]
  exact eq_sub_of_add_eq (eq_sub_of_add_eq e)

/-- The reverse order is justified by analyticity at the actual point. -/
theorem exchange (a : AnalyticAt ℝ f x) :
    timeD (part true f) x = part true (timeD f) x := by
  have d := a.fderiv.differentiableAt
  have e := a.contDiffAt.isSymmSndFDerivAt_of_omega
  unfold part timeD
  rw [fderiv_clm_apply d (differentiableAt_const _), fderiv_clm_apply d (differentiableAt_const _)]
  simp
  exact e _ _

end Domino.Motif.Eight.WideTime
