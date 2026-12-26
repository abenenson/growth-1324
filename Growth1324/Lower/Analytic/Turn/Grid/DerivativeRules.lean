module

public import Growth1324.Lower.Analytic.Turn.Grid.CompactCell
public import Growth1324.Lower.Analytic.Turn.Grid.StationaryPartials

/-! # Ordered spatial product and quotient rules on analytic germs -/
@[expose] public section
namespace Domino.Motif.Eight.Spatial
open Station Compact Filter Topology
set_option maxHeartbeats 500000

open Pilot
variable {x : Point} {f g : Fn}

theorem diffPart (a : AnalyticAt ℝ f x) (i : Bool) :
    DifferentiableAt ℝ (part i f) x := by
  exact a.fderiv.differentiableAt.clm_apply (differentiableAt_const _)

theorem addOne (a : AnalyticAt ℝ f x) (b : AnalyticAt ℝ g x) (i : Bool) :
    part i (fun y ↦ f y + g y) x = part i f x + part i g x := by
  unfold part
  rw [fderiv_fun_add a.differentiableAt b.differentiableAt]
  rfl

theorem addTwo (a : AnalyticAt ℝ f x) (b : AnalyticAt ℝ g x) (i j : Bool) :
    part j (part i (fun y ↦ f y + g y)) x = part j (part i f) x + part j (part i g) x := by
  have e : part i (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ part i f y + part i g y := by
    filter_upwards [a.eventually_analyticAt,b.eventually_analyticAt] with y c d using addOne c d i
  rw [(part_congr j e).eq_of_nhds]
  unfold part
  erw [fderiv_fun_add (diffPart a i) (diffPart b i)]
  rfl

theorem negOne (f : Fn) (x : Point) (i : Bool) :
    part i (fun y ↦ -f y) x = -part i f x := by
  unfold part
  rw [fderiv_fun_neg]
  rfl

theorem negTwo (f : Fn) (x : Point) (i j : Bool) :
    part j (part i (fun y ↦ -f y)) x = -part j (part i f) x := by
  rw [show part i (fun y ↦ -f y) = fun y ↦ -part i f y from funext fun y ↦ negOne f y i,
    negOne]

theorem mulOne (a : AnalyticAt ℝ f x) (b : AnalyticAt ℝ g x) (i : Bool) :
    part i (fun y ↦ f y * g y) x = part i f x*g x + f x*part i g x := by
  unfold part
  rw [fderiv_fun_mul a.differentiableAt b.differentiableAt]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem mulTwo (a : AnalyticAt ℝ f x) (b : AnalyticAt ℝ g x) (i j : Bool) :
    part j (part i (fun y ↦ f y*g y)) x =
      (part j (part i f) x*g x + f x*part j (part i g) x) +
      (part i f x*part j g x + part j f x*part i g x) := by
  have e : part i (fun y ↦ f y*g y) =ᶠ[𝓝 x] fun y ↦ part i f y*g y + f y*part i g y := by
    filter_upwards [a.eventually_analyticAt,b.eventually_analyticAt] with y c d using mulOne c d i
  have c := diffPart a i
  have d := diffPart b i
  rw [(part_congr j e).eq_of_nhds]
  unfold part
  erw [fderiv_fun_add (c.mul b.differentiableAt) (a.differentiableAt.mul d),
    fderiv_fun_mul c b.differentiableAt,fderiv_fun_mul a.differentiableAt d]
  unfold part
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring!

theorem cancelNear (f : Fn) (b : AnalyticAt ℝ g x) (p : 0 < g x) :
    (fun y ↦ f y/g y*g y) =ᶠ[𝓝 x] f := by
  filter_upwards [b.continuousAt.eventually_ne p.ne'] with y hy using div_mul_cancel₀ _ hy

theorem divOne (a : AnalyticAt ℝ f x) (b : AnalyticAt ℝ g x) (p : 0 < g x) (i : Bool) :
    part i (fun y ↦ f y/g y) x = (part i f x - f x/g x*part i g x)/g x := by
  have e := (part_congr i (cancelNear f b p)).eq_of_nhds
  erw [mulOne (a.div b p.ne') b] at e
  rw [eq_div_iff p.ne']
  exact eq_sub_of_add_eq e

theorem divTwo (a : AnalyticAt ℝ f x) (b : AnalyticAt ℝ g x) (p : 0 < g x) (i j : Bool) :
    let q := fun y ↦ f y/g y
    part j (part i q) x =
      (part j (part i f) x - q x*part j (part i g) x -
        (part i q x*part j g x + part j q x*part i g x))/g x := by
  have e := (part_congr j (part_congr i (cancelNear f b p))).eq_of_nhds
  erw [mulTwo (a.div b p.ne') b] at e
  dsimp only
  rw [eq_div_iff p.ne']
  change (part j (part i (fun y ↦ f y / g y)) x*g x + f x/g x*part j (part i g) x) +
    (part i (fun y ↦ f y/g y) x*part j g x + part j (fun y ↦ f y/g y) x*part i g x) = _ at e
  linarith only [e]

end Domino.Motif.Eight.Spatial
