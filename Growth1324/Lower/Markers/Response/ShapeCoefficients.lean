module

public import Growth1324.Lower.Markers.Response.TotalSourceBounds

/-! # Two independent shape coefficients of the signed response -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Filter Topology
set_option maxHeartbeats 500000

def tailIndex (i : Bool) : Fin 6 := if i then 4 else 5
def tailPrice (i : Bool) (s t : ℝ) := if i then chosen.dt s t else chosen.dll s t

theorem solveExtra (t v q z a b r : ℝ) (ht : 0 < t) :
    solveA t v q z a (t*(b+r*t⁻¹)) =
      solveA t v q z a (t*b) + r*(t*v/coupledDen t v q z) := by
  rw [solveA,solveA,← mul_div_assoc,← add_div]
  congr 1
  field_simp
  ring

theorem tailKick (i : Bool) (s t e v : ℝ) (Z C : Six) (r : ℝ) (h : 0 < t) :
    kick s t e v Z C ((unpack (unit6 (tailIndex i))).scale t⁻¹) 0 (0,r) =
      chosen.J s t (recovered t e v Z C) - chosen.H s t*v +
        r * (tailPrice i s t * (t*v/coupledDen t v (q0 t e Z C) Z.empty)) := by
  have w (b c : ℝ) : t*(b + (c+r*t⁻¹)) = t*((b+c)+r*t⁻¹) := by rw [add_assoc]
  cases i
  · change kick s t e v Z C ((unpack ((0,0,0),(0,0,1))).scale t⁻¹) 0 (0,r) = _
    simp only [kick,mul_zero,add_zero,Weights.J,recovered,offset,Six.plus,Six.scale,
      unpack,mul_one,tailPrice,Bool.false_eq_true,ite_false,q0,w,solveExtra t _ _ _ _ _ r h]
    ring
  change kick s t e v Z C ((unpack ((0,0,0),(0,1,0))).scale t⁻¹) 0 (0,r) = _
  simp only [kick,mul_zero,add_zero,Weights.J,recovered,offset,Six.plus,Six.scale,
    unpack,mul_one,tailPrice,ite_true,q0,w,solveExtra t _ _ _ _ _ r h]
  ring

def tailShift (i : Bool) (x : Point) :=
  tailPrice i x.1 x.2.1 * (x.2.1*x.2.2 / Short.D x.2.1 x.2.2)

theorem tailTilt (i : Bool) (x : Point) (ht : 0 < x.2.1) (r : ℝ) :
    tilt (x,unit6 (tailIndex i)) (0,r) = kernel8 x + r*tailShift i x := by
  have z : (unpack (unit6 (tailIndex i))).empty = 0 := by cases i <;> rfl
  have n : ((unpack (unit6 (tailIndex i))).scale x.2.1⁻¹).empty = 0 := by
    rw [Six.scale]
    exact mul_eq_zero_of_right _ z
  simp only [tilt,emptyShift,n,mul_zero,zero_div]
  rw [tailKick _ _ _ _ _ _ _ _ ht,(Short.sources x.2.1 x.2.2 x.1).den]
  rfl

def tailRatio (i : Bool) (x : Point) := tailShift i x / chosen.cs x.1 x.2.1

theorem tailGerm (i : Bool) :
    tailRatio i =ᶠ[𝓝 actual.point] coefficient (tailIndex i) := by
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
    safe (unit6 (tailIndex i))).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 (0:ℝ)).prodMk d) rfl
  have j := (d.mul_const (tailShift i x)).const_add (kernel8 x)
  rw [one_mul] at j
  have e := k.unique (j.congr_of_eventuallyEq (Eventually.of_forall (tailTilt i x lo)))
  rw [coefficient,responseMap,tailRatio,e]

end
end Domino.Motif.Eight.Trajectory
