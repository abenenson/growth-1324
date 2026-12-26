module

public import Growth1324.Lower.Analytic.Turn.Graph.TimeOrder

/-! # The two center fibers and their strict residual margins -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Set Filter Topology
noncomputable section

variable {s t z : ℝ}

theorem centerWindow : Station.center.2.1 ∈ Icc tlo thi := by
  exact ⟨sub_le_self _ (by norm_num),le_add_of_nonneg_right (by norm_num)⟩

theorem centerIn : Station.center ∈ domain := by
  exact wide_in_domain (seed_wide (ChordSigns.lineMem centerWindow))

theorem project {y : Point} (h : y ∈ domain) : (y.1,y.2.1) ∈ base := by
  exact ⟨⟨h.1.1,h.1.2.1⟩,h.2.1,h.2.2.1⟩

theorem lowHeight (p : (s,t,z) ∈ domain) (e : 0 < G (s,t,z)) : z < height (s,t) := by
  have q := project p
  by_contra! h
  have a := (G_down WideTime.path q).antitoneOn (graph.val _ q) ⟨p.1.2.2,p.2.2.2⟩ h
  exact (not_lt.mpr (a.trans_eq (graph.eqn _ q))) e

theorem highHeight (p : (s,t,z) ∈ domain) (e : G (s,t,z) < 0) : height (s,t) < z := by
  have q := project p
  by_contra! h
  have a := (G_down WideTime.path q).antitoneOn ⟨p.1.2.2,p.2.2.2⟩ (graph.val _ q) h
  exact (not_lt.mpr ((graph.eqn _ q).symm.trans_le a)) e

/-- At the fixed center marker, the clock and value may vary independently within the seed. -/
theorem centerChord (h : (Station.center.1,t,z) ∈ seed) :
    ∃ a b : ℝ, 1 ≤ a ∧ a < 40 ∧ b < -1/20 ∧
      G (Station.center.1,t,z) - G Station.center = (t-Station.center.2.1)*a + (z-Station.center.2.2)*b := by
  have seg : segment ℝ Station.center (Station.center.1,t,z) ⊆ wide :=
    (convex_point _ _).segment_subset (seed_wide (ChordSigns.lineMem centerWindow)) (seed_wide h)
  obtain ⟨u,hu,e⟩ := scalar_chord (x := Station.center) (y := (Station.center.1,t,z)) (f := G)
    (fun _ m ↦ (ordered_remainder.station (wide_rect (seg m))).2.1.differentiableAt)
  have w := seg hu
  refine ⟨_,_,Gt (wide_rect w),WideTime.path.time u w,WideTime.path.vertical u w,?_⟩
  have d : (Station.center.1,t,z) - Station.center = (0,t-Station.center.2.1,z-Station.center.2.2) :=
    Prod.ext (sub_self _) rfl
  rw [e,d,linear,zero_mul,zero_add]

theorem lowFiber :
    Station.center.2.2-1/10^32 < height (Station.center.1,tlo) ∧ height (Station.center.1,tlo) < Station.center.2.2 := by
  obtain ⟨l,r⟩ := abs_le.mp WideTime.path.centerG
  have a := seedEnds.1
  have b := ChordSigns.lineMem (left_mem_Icc.mpr (centerWindow.1.trans centerWindow.2))
  constructor
  · refine lowHeight (wide_in_domain (seed_wide a)) ?_
    obtain ⟨u,v,_,hi,neg,e⟩ := centerChord a
    rw [show tlo-Station.center.2.1 = -(1/10^35) by unfold tlo; ring,
      show Station.center.2.2-1/10^32-Station.center.2.2 = -(1/10^32) by ring] at e
    linarith only [hi,neg,e,l]
  refine highHeight (wide_in_domain (seed_wide b)) ?_
  obtain ⟨u,v,lo,_,_,e⟩ := centerChord b
  rw [show tlo-Station.center.2.1 = -(1/10^35) by unfold tlo; ring,sub_self] at e
  linarith only [lo,e,r]

theorem highFiber :
    Station.center.2.2 < height (Station.center.1,thi) ∧ height (Station.center.1,thi) < Station.center.2.2+1/10^32 := by
  obtain ⟨l,r⟩ := abs_le.mp WideTime.path.centerG
  have a := ChordSigns.lineMem (right_mem_Icc.mpr (centerWindow.1.trans centerWindow.2))
  have b := seedEnds.2
  constructor
  · refine lowHeight (wide_in_domain (seed_wide a)) ?_
    obtain ⟨u,v,lo,_,_,e⟩ := centerChord a
    rw [show thi-Station.center.2.1 = 1/10^35 from add_sub_cancel_left _ _,sub_self] at e
    linarith only [lo,e,l]
  refine highHeight (wide_in_domain (seed_wide b)) ?_
  obtain ⟨u,v,_,hi,neg,e⟩ := centerChord b
  rw [show thi-Station.center.2.1 = 1/10^35 from add_sub_cancel_left _ _,add_sub_cancel_left] at e
  linarith only [hi,neg,e,r]

theorem centerSeeds : lift Station.center.1 tlo ∈ seed ∧ lift Station.center.1 thi ∈ seed := by
  have d := centerWindow.1.trans centerWindow.2
  exact ⟨⟨⟨le_rfl,le_rfl,lowFiber.1.le⟩,le_rfl,d,lowFiber.2.le.trans
    (le_add_of_nonneg_right (by norm_num))⟩,
    ⟨⟨le_rfl,d,(sub_le_self _ (by norm_num)).trans highFiber.1.le⟩,le_rfl,le_rfl,highFiber.2.le⟩⟩

theorem centerMargins : lossAt Station.center.1 tlo < -6/10^36 ∧ 6/10^36 < lossAt Station.center.1 thi := by
  have a := clockGain (wide_in_domain (seed_wide centerSeeds.1)) centerIn
    centerWindow.1 lowFiber.2.le
  have b := clockGain centerIn (wide_in_domain (seed_wide centerSeeds.2))
    centerWindow.2 highFiber.1.le
  change lossAt Station.center.1 tlo + chosen.x*(Station.center.2.1-tlo) ≤ F Station.center at a
  change F Station.center + chosen.x*(thi-Station.center.2.1) ≤ lossAt Station.center.1 thi at b
  rw [show Station.center.2.1-tlo = 1/10^35 from sub_sub_cancel _ _] at a
  rw [show thi-Station.center.2.1 = 1/10^35 from add_sub_cancel_left _ _] at b
  have x : 7/10 < chosen.x := by norm_num [chosen]
  obtain ⟨l,r⟩ := abs_le.mp WideTime.path.centerF
  exact ⟨by linarith only [a,x,r],by linarith only [b,x,l]⟩

end
end Domino.Motif.Eight.Trajectory
