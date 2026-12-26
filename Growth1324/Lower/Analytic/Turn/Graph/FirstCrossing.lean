module

public import Growth1324.Lower.Analytic.Turn.Graph.SeparatedSlopes

/-! # The first stationary turn on the closed trajectory -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

variable {f : ℝ → Point} {w D : ℝ}

/-- The time residual selects zero uniquely. On this fiber the second
equation reduces to the affine axis equation. -/
theorem Track.start (h : Track f) : f 0 = startPoint := by
  have m : (0 : ℝ) ∈ Icc 0 finish := left_mem_Icc.mpr finishPos.le
  have z : (0 : ℝ) ∈ Icc 0 thi := left_mem_Icc.mpr (topTime.1.trans topTime.2.1).le
  have same : lossAt 0 (size8 f 0) = lossAt 0 0 := by
    rw [h.zero 0 m,bottom m,neg_zero]
  have clock := (lossStrict m).injOn (h.clock m) z same
  have e := (h.sec.eqn 0 m).self_of_nhds
  rw [h.sec.coords m,clock] at e
  have v : secondEq kernel8 (0,0,value8 f 0) = 0 := congrArg (fun x : Point ↦ x.2.2) e
  have y : value8 f 0 = 1 := by
    simp only [secondEq,kernel8_axis,zero_mul,add_zero] at v
    exact (sub_eq_zero.mp v).symm
  rw [h.sec.coords m,clock,y]
  rfl

theorem Track.toRight (h : Track f) : Section8 f 0 right := by
  have sub : Icc (0 : ℝ) right ⊆ Icc 0 finish :=
    Icc_subset_Icc le_rfl geometry.2.2.2.1.le
  exact ⟨fun s hs ↦ h.sec.smooth s (sub hs),fun s hs ↦ h.sec.eqn s (sub hs),
    fun s hs ↦ h.sec.rank s (sub hs)⟩

/-- All fields refer to the same trajectory, marker and value derivative. -/
structure FirstCrossing (f : ℝ → Point) (w D : ℝ) : Prop where
  track : Track f
  start : f 0 = startPoint
  marker : w ∈ Ioo left right
  turn : Turn (size8 f) (value8 f) w D
  off : OffSite w (size8 f w) (value8 f w)
  speed : speed8 (f w) 0 D
  size : crossingSize (size8 f w)

/-- The falling comparison is taken at the right endpoint of the crossing. -/
theorem Track.crossing (h : Track f) : ∃ w D, FirstCrossing f w D := by
  have r := geometry.2.2.2.1
  have fall := h.fallOn (left_mem_Icc.mpr r.le)
  have inside : ∀ s ∈ Ioo left right, f s ∈ wide :=
    fun _ hs ↦ h.band ⟨hs.1.le,(hs.2.trans r).le⟩
  obtain ⟨u,hu,d,t,o,v,c⟩ := BlockDiv.turnOfSection h.toRight h.start h.rise fall inside
  exact ⟨u,d,h,h.start,hu,t,o,v,c⟩

theorem firstCrossing : ∃ f w D, FirstCrossing f w D := by
  obtain ⟨g,h⟩ := stationary
  exact ⟨g,h.crossing⟩

theorem FirstCrossing.band (h : FirstCrossing f w D) : w ∈ Icc left finish := by
  exact ⟨h.marker.1.le,(h.marker.2.trans geometry.2.2.2.1).le⟩
/-- The marker and the two coordinates of the trajectory at its first crossing form a point in `wide`. -/
theorem FirstCrossing.widePoint (h : FirstCrossing f w D) :
    (w,size8 f w,value8 f w) ∈ wide := by
  rw [← h.track.sec.coords (markerRange h.band)]
  exact h.track.band h.band

/-- Invertibility forces the actual derivatives to be the certified pair. -/
theorem FirstCrossing.tangent (h : FirstCrossing f w D) :
    deriv (size8 f) w = 0 ∧ deriv (value8 f) w = D := by
  have m := markerRange h.band
  have e := (h.track.sec.rank w m).2 ((h.track.sec.speed m).trans h.speed.symm)
  exact Prod.mk.inj (Prod.mk.inj e).2

theorem FirstCrossing.first (h : FirstCrossing f w D) :
    (∀ s ∈ Ioo 0 w, 0 < deriv (size8 f) s) ∧ deriv (size8 f) w = 0 := by
  exact ⟨fun s hs ↦ (h.turn.interior s hs).2.2.2,h.tangent.1⟩

theorem FirstCrossing.reducedZero (h : FirstCrossing f w D) : M (f w) = 0 := by
  exact (speedZero (h.track.box w (markerRange h.band)) h.speed).mp rfl

end
end Domino.Motif.Eight.Trajectory
