module

public import Growth1324.Lower.Analytic.Slope.Test.FiniteTest

/-! # The total-source coefficient on a stationary neighborhood -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Filter Topology
set_option maxHeartbeats 500000

theorem shiftTotal (t z v c r : ℝ) (ht : 0 < t) :
    simpleQ t v z (c + r*t⁻¹) = simpleQ t v z c + r / simpleDen t v := by
  rw [simpleQ,simpleQ,← add_div]
  congr 1
  field_simp
  ring

/-- The total slot does not feed the empty equation or any shape solve. -/
theorem totalKick (s t e v : ℝ) (Z C : Six) (r : ℝ) (ht : 0 < t) :
    kick s t e v Z C ⟨0,0,t⁻¹,0,0,0⟩ 0 (0,r) =
      chosen.J s t (recovered t e v Z C) - chosen.H s t*v +
        r * (t*v/simpleDen t v) := by
  simp only [kick,mul_zero,add_zero,Weights.J,recovered,offset,Six.plus,Six.scale,
    shiftTotal t Z.val v C.val r ht]
  ring

theorem totalTilt (x : Point) (ht : 0 < x.2.1) (r : ℝ) :
    tilt (x,unit6 2) (0,r) = kernel8 x + r*(x.2.1*x.2.2/simpleDen x.2.1 x.2.2) := by
  have a : (unpack (unit6 2)).scale x.2.1⁻¹ = ⟨0,0,x.2.1⁻¹,0,0,0⟩ := by
    change (unpack ((0,0,1),(0,0,0))).scale _ = _
    simp [unpack,Six.scale]
  simp only [tilt,a,emptyShift,mul_zero,zero_div]
  exact totalKick _ _ _ _ _ _ _ ht

def freeRatio (x : Point) := (x.2.1*x.2.2/simpleDen x.2.1 x.2.2) / chosen.cs x.1 x.2.1

theorem totalFormula (x : Point) (sm : x.1 ≤ 1) (lo : 0 < x.2.1) (hi : x.2.1 ≤ 1/5)
    (safe : safeAt x.1 x.2.1 x.2.2) : coefficient 2 x = freeRatio x := by
  have i := hasDerivAt_id' (0 : ℝ)
  have k := (tilt_diff sm lo hi safe (unit6 2)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 (0:ℝ)).prodMk i) rfl
  have j := (i.mul_const (x.2.1*x.2.2/simpleDen x.2.1 x.2.2)).const_add (kernel8 x)
  rw [one_mul] at j
  have e := k.unique (j.congr_of_eventuallyEq (Eventually.of_forall (totalTilt x lo)))
  rw [coefficient,responseMap,freeRatio,e]

theorem totalGerm : freeRatio =ᶠ[𝓝 actual.point] coefficient 2 := by
  have h := actual.cert.turn
  have near := (kernel8_smooth (x := actual.point) h.small h.size_pos.le h.upper h.safe).2
  have s : Continuous (fun x : Point ↦ x.1) := continuous_fst
  have t : Continuous (fun x : Point ↦ x.2.1) := continuous_snd.fst
  have u : actual.point.2.1 < 1/5 :=
    (actual.facts.2.1.2.2.1.trans geometry.2.2.2.2.2.2.2.1).trans_lt (by norm_num)
  filter_upwards [near,s.continuousAt.eventually (gt_mem_nhds actualSmall),
    t.continuousAt.eventually (lt_mem_nhds (show 0 < actual.point.2.1 from h.size_pos)),
    t.continuousAt.eventually (gt_mem_nhds u)] with x safe a b c
  exact (totalFormula x (show x.1 < 1 from a).le b (show x.2.1 < 1/5 from c).le safe).symm

end
end Domino.Motif.Eight.Trajectory
