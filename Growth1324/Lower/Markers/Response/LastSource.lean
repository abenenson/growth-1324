module

public import Growth1324.Lower.Markers.Response.SignedEntries

/-! # Propagation of the last-source coefficient through both tail solves -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Filter Topology
set_option maxHeartbeats 550000

def lastMultiplier (s t v j z d : ℝ) :=
  (t*chosen.leafExtra s + chosen.dt s t * (simpleDen t v * (t*chosen.y) / d) +
    chosen.dll s t * (t*(simpleDen t v+j+t*v*z) / d)) * (t*v/d)

theorem linearLast (s t v q z j a b c e k l r : ℝ) :
    let d := coupledDen t v q z
    let w := l+r*(t*v/d)
    let run := fun x ↦ 1+t*(v*a)+chosen.dl s t*(x-t*v) +
      chosen.dt s t*(solveA t v q z (t*chosen.y*x) b - t*chosen.y*x) +
      chosen.dll s t*(solveA t v q z (t*x*j+t*x)
        (t*(x*(chosen.x*j+c)+e+k))-t*x)
    run w = run l + r * lastMultiplier s t v j c d := by
  dsimp only [lastMultiplier,solveA,Weights.dl]
  generalize coupledDen t v q z = D
  unfold simpleDen
  ring

theorem lastKick (s t e v : ℝ) (Z C : Six) (r : ℝ) (h : 0 < t) :
    kick s t e v Z C ((unpack (unit6 3)).scale t⁻¹) 0 (0,r) =
      chosen.J s t (recovered t e v Z C) - chosen.H s t*v +
        r * lastMultiplier s t v (q1 t e Z C) Z.single
          (coupledDen t v (q0 t e Z C) Z.empty) := by
  change kick s t e v Z C ((unpack ((0,0,0),(1,0,0))).scale t⁻¹) 0 (0,r) = _
  simp only [kick,mul_zero,add_zero,Weights.J,recovered,offset,Six.plus,Six.scale,unpack,mul_one,
    show t*(v*Z.l+(C.l+r*t⁻¹)) = t*((v*Z.l+C.l)+r*t⁻¹) by rw [add_assoc],
    solveExtra t _ _ _ _ _ r h]
  rw [sub_add_eq_add_sub]
  exact congrArg (fun y ↦ y - chosen.H s t*v)
    (linearLast s t v (q0 t e Z C) Z.empty (q1 t e Z C) (simpleQ t v Z.val C.val)
      (t*(v*Z.tree+C.tree)) Z.single (v*Z.ll) C.ll (aL t e v Z C) r)

def lastShift (x : Point) :=
  lastMultiplier x.1 x.2.1 x.2.2 (Short.single x.2.1) (Short.zs x.2.1) (Short.D x.2.1 x.2.2)

theorem lastTilt (x : Point) (ht : 0 < x.2.1) (r : ℝ) :
    tilt (x,unit6 3) (0,r) = kernel8 x + r*lastShift x := by
  have n : ((unpack (unit6 3)).scale x.2.1⁻¹).empty = 0 := mul_zero _
  have e := Short.sources x.2.1 x.2.2 x.1
  simp only [tilt,emptyShift,n,mul_zero,zero_div]
  rw [lastKick _ _ _ _ _ _ _ ht,e.den,e.singleton,e.singleZ]
  rfl

def lastRatio (x : Point) := lastShift x / chosen.cs x.1 x.2.1

theorem lastGerm :
    lastRatio =ᶠ[𝓝 actual.point] coefficient 3 := by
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
    safe (unit6 3)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 (0:ℝ)).prodMk d) rfl
  have j := (d.mul_const (lastShift x)).const_add (kernel8 x)
  rw [one_mul] at j
  have e := k.unique (j.congr_of_eventuallyEq (Eventually.of_forall (lastTilt x lo)))
  rw [coefficient,responseMap,lastRatio,e]

end
end Domino.Motif.Eight.Trajectory
