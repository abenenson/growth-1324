module

public import Growth1324.Lower.Analytic.Slope.Turn.TurnSpeed

/-! # Six common coefficients for the derivative at the first turn -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Filter Topology
set_option maxHeartbeats 450000

def axisLine := tangent actual.marker actual.point.2.1 actual.point.2.2 actual.slope

theorem lineCenter : axisLine actual.marker = actual.point := by
  exact tangent_center _ _ _ _

theorem lineSpeed : HasDerivAt axisLine (1,0,actual.slope) actual.marker := by
  have j := hasDerivAt_id' actual.marker
  have v := (((j.sub_const actual.marker).mul_const actual.slope).const_add actual.point.2.2)
  rw [one_mul] at v
  exact j.prodMk ((hasDerivAt_const _ _).prodMk v)

/-- Empty, single, total, last, tree and pair, in pack order. -/
def coord6 (a : Packed) : Fin 6 → ℝ := ![a.1.1,a.1.2.1,a.1.2.2,a.2.1,a.2.2.1,a.2.2.2]
def unit6 : Fin 6 → Packed :=
  ![((1,0,0),0),((0,1,0),0),((0,0,1),0),(0,(1,0,0)),(0,(0,1,0)),(0,(0,0,1))]

theorem restore6 (a : Packed) : ∑ i, coord6 a i • unit6 i = a := by
  ext <;> simp [Fin.sum_univ_succ,coord6,unit6]

def coefficient (i : Fin 6) (x : Point) := responseMap (x,unit6 i)

theorem coefficientSpeed (i : Fin 6) :
    HasDerivAt (coefficient i ∘ axisLine)
      (part true (coefficient i) actual.point +
        actual.slope * part false (coefficient i) actual.point) actual.marker := by
  have t := actual.cert.turn
  have s := response_smooth (x := (actual.point,unit6 i)) t.pos t.small t.size_pos t.upper t.safe
  have k : DifferentiableAt ℝ (coefficient i) actual.point :=
    (s.differentiableAt one_ne_zero).comp actual.point
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have h := k.hasFDerivAt.comp_hasDerivAt_of_eq actual.marker lineSpeed lineCenter.symm
  rw [linear,one_mul,zero_mul,add_zero] at h
  exact h

theorem responseGerm (A : ℝ → Packed) :
    (fun r ↦ responseMap (axisLine r,A r)) =ᶠ[𝓝 actual.marker]
      fun r ↦ ∑ i, coefficient i (axisLine r) * coord6 (A r) i := by
  have h := actual.cert.turn
  have near := (kernel8_smooth (x := actual.point) h.small h.size_pos.le h.upper h.safe).2
  have l : Tendsto axisLine (𝓝 actual.marker) (𝓝 actual.point) := by
    simpa only [lineCenter] using lineSpeed.continuousAt.tendsto
  filter_upwards [l.eventually near,lt_mem_nhds h.pos,gt_mem_nhds actualSmall] with r k p q
  have e := sourceForm_apply (z := axisLine r) p (show r < 1 from q).le h.size_pos h.upper k
  conv_lhs => rw [← e,← restore6 (A r),map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,smul_eq_mul,e,mul_comm]
  rfl

theorem coordDiff {A : ℝ → Packed} (h : DifferentiableAt ℝ A actual.marker) (i : Fin 6) :
    DifferentiableAt ℝ (fun r ↦ coord6 (A r) i) actual.marker := by
  fin_cases i
  · exact h.fst.fst
  · exact h.fst.snd.fst
  · exact h.fst.snd.snd
  · exact h.snd.fst
  · exact h.snd.snd.fst
  · exact h.snd.snd.snd

def feed (A : ℝ → Packed) (i : Fin 6) (r : ℝ) := coord6 (A r) i

theorem responseSlope {A : ℝ → Packed} (h : DifferentiableAt ℝ A actual.marker) :
    deriv (fun r ↦ responseMap (axisLine r,A r)) actual.marker =
      ∑ i, ((part true (coefficient i) actual.point +
          actual.slope * part false (coefficient i) actual.point) * feed A i actual.marker +
        coefficient i actual.point * deriv (feed A i) actual.marker) := by
  rw [(responseGerm A).deriv_eq]
  apply HasDerivAt.deriv
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have d := (coefficientSpeed i).mul (coordDiff h i).hasDerivAt
  rw [Function.comp_apply,lineCenter] at d
  exact d

end
end Domino.Motif.Eight.Trajectory
