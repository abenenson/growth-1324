module

public import Growth1324.Lower.Markers.Response.LastSourceBounds

/-! # Response to the singleton source via the coupled pair equation -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Filter Topology
set_option maxHeartbeats 500000

theorem oneShift (t e q z b a r : ℝ) (h : 0 < t) :
    solveQ t e q z a (t*(b+r*t⁻¹)) = solveQ t e q z a (t*b) +
      r*((1-t*q)/coupledDen t e q z) := by
  rw [solveQ,solveQ,← mul_div_assoc,← add_div]
  congr 1
  field_simp
  ring

theorem throughPair (t v q z j l c k r : ℝ) :
    solveA t v q z (t*l*(j+r)+t*l) (t*(l*(chosen.x*(j+r)+c)+k)) =
      solveA t v q z (t*l*j+t*l) (t*(l*(chosen.x*j+c)+k)) + r*(t*l/coupledDen t v q z) := by
  dsimp only [solveA]
  rw [← mul_div_assoc,← add_div]
  congr 1
  unfold simpleDen
  ring

theorem singleKick (s t e v : ℝ) (Z C : Six) (r : ℝ) (h : 0 < t) :
    kick s t e v Z C ((unpack (unit6 1)).scale t⁻¹) 0 (0,r) =
      chosen.J s t (recovered t e v Z C) - chosen.H s t*v +
        r * (chosen.dll s t * (t*aL t e v Z C/coupledDen t v (q0 t e Z C) Z.empty) *
          ((1-t*q0 t e Z C)/coupledDen t e (q0 t e Z C) Z.empty)) := by
  change kick s t e v Z C ((unpack ((0,1,0),(0,0,0))).scale t⁻¹) 0 (0,r) = _
  simp only [kick,mul_zero,add_zero,Weights.J,recovered,offset,Six.plus,Six.scale,unpack,mul_one,
    show t*(e*Z.single+(C.single+r*t⁻¹)) = t*((e*Z.single+C.single)+r*t⁻¹) by rw [add_assoc],
    oneShift t _ _ _ _ _ r h,add_assoc _ (v*Z.ll) C.ll,aL,q0]
  rw [throughPair]
  ring

def singleShift (x : Point) :=
  let s := S x
  let t := T x
  let v := Y x
  chosen.dll s t * (t*aL t (u t) v (lastSix s t) (wholeSix s t)/Short.D t v) *
    ((1-t*Short.q t)/Short.D t (u t))

theorem singleTilt (x : Point) (ht : 0 < x.2.1) (r : ℝ) :
    tilt (x,unit6 1) (0,r) = kernel8 x + r*singleShift x := by
  have n : ((unpack (unit6 1)).scale x.2.1⁻¹).empty = 0 := mul_zero _
  have e := Short.sources x.2.1 x.2.2 x.1
  simp only [tilt,emptyShift,n,mul_zero,zero_div]
  rw [singleKick _ _ _ _ _ _ _ ht,e.den,e.den,e.empty]
  rfl

def singleRatio (x : Point) := singleShift x / chosen.cs x.1 x.2.1
/-- Near the actual point the singleton-source ratio gives response coefficient 1. -/
theorem singleGerm :
    singleRatio =ᶠ[𝓝 actual.point] coefficient 1 := by
  have h := actual.cert.turn
  have near := (kernel8_smooth (x := actual.point) h.small h.size_pos.le h.upper h.safe).2
  have u : actual.point.2.1 < 1/5 :=
    (actual.facts.2.1.2.2.1.trans geometry.2.2.2.2.2.2.2.1).trans_lt (by norm_num)
  have s : Continuous (fun x : Point ↦ x.1) := continuous_fst
  have t : Continuous (fun x : Point ↦ x.2.1) := continuous_snd.fst
  filter_upwards [near,s.continuousAt.eventually (gt_mem_nhds actualSmall),
    t.continuousAt.eventually (lt_mem_nhds (show 0 < actual.point.2.1 from h.size_pos)),
    t.continuousAt.eventually (gt_mem_nhds u)] with x safe a b c
  have lo : 0 < x.2.1 := b
  have d := hasDerivAt_id' (0 : ℝ)
  have k := (tilt_diff (z := x) (show x.1 < 1 from a).le lo (show x.2.1 < 1/5 from c).le
    safe (unit6 1)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 (0:ℝ)).prodMk d) rfl
  have j := (d.mul_const (singleShift x)).const_add (kernel8 x)
  rw [one_mul] at j
  have e := k.unique (j.congr_of_eventuallyEq (Eventually.of_forall (singleTilt x lo)))
  rw [coefficient,responseMap,singleRatio,e]

end
end Domino.Motif.Eight.Trajectory
