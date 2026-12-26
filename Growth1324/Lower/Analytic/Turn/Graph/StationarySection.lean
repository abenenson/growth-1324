module

public import Growth1324.Lower.Analytic.Turn.Graph.GraphFaces
public import Growth1324.Lower.Analytic.Crossing.ClosedExtension

/-! # A stationary section on the full closed marker interval -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Set Filter Topology
noncomputable section

theorem baseRect : Icc (0:ℝ) finish ×ˢ Icc (0:ℝ) thi ⊆ base := by
  intro p hp
  exact ⟨⟨hp.1.1,hp.2.1⟩,hp.1.2,hp.2.2⟩

theorem graphCont : ContinuousOn (fun p : ℝ × ℝ ↦ lift p.1 p.2) base := by
  exact continuousOn_fst.prodMk (continuousOn_snd.prodMk graph.cont)

theorem lossCont :
    ContinuousOn (Function.uncurry lossAt) (Icc (0:ℝ) finish ×ˢ Icc (0:ℝ) thi) := by
  have a : ContinuousOn F domain :=
    fun _ h ↦ (ordered_remainder.station (domain_rect h)).1.continuousAt.continuousWithinAt
  exact a.comp (graphCont.mono baseRect) (fun _ h ↦ liftMem (baseRect h))

theorem rootTime :
    ∃ u : ℝ → ℝ, ContinuousOn u (Icc 0 finish) ∧
      ∀ s ∈ Icc 0 finish, u s ∈ Icc 0 thi ∧ lossAt s (u s) = 0 := by
  refine compact_root (f := lossAt) lossCont ?_ ?_
  · intro s hs
    have c : ContinuousOn (lossAt s) (Icc 0 thi) :=
      lossCont.comp (f := fun t : ℝ ↦ (s,t)) (continuousOn_const.prodMk continuousOn_id)
        (fun _ ht ↦ ⟨hs,ht⟩)
    have l : lossAt s 0 ≤ 0 := (bottom hs).trans_le (neg_nonpos.mpr hs.1)
    exact intermediate_value_Icc (topTime.1.trans topTime.2.1).le c
      (show (0:ℝ) ∈ Icc (lossAt s 0) (lossAt s thi) from ⟨l,(topSign hs).le⟩)
  intro s hs t ht u hu a b
  exact (lossStrict hs).injOn ht hu (a.trans b.symm)

/-- Time, vertical value and both original equations on the closed interval. -/
structure Track (f : ℝ → Point) : Prop where
  sec : Section8 f 0 finish
  box : ∀ s ∈ Icc 0 finish, f s ∈ domain
  onGraph : ∀ s ∈ Icc 0 finish, f s = lift s (size8 f s)
  zero : ∀ s ∈ Icc 0 finish, lossAt s (size8 f s) = 0

theorem finishPos : 0 < finish := by
  obtain ⟨a,b,c,d,_⟩ := geometry
  exact lt_trans (by norm_num) (a.trans_lt (b.trans (c.trans d)))

theorem stationary : ∃ f, Track f := by
  obtain ⟨u,c,h⟩ := rootTime
  let f := fun s ↦ lift s (u s)
  have m : MapsTo (fun s ↦ (s,u s)) (Icc 0 finish) base :=
    fun s hs ↦ baseRect (show (s,u s) ∈ Icc (0:ℝ) finish ×ˢ Icc (0:ℝ) thi from
      ⟨hs,(h s hs).1⟩)
  have cf : ContinuousOn f (Icc 0 finish) :=
    graphCont.comp (continuousOn_id.prodMk c) m
  have d : ∀ s ∈ Icc 0 finish, f s ∈ domain := fun _ hs ↦ liftMem (m hs)
  have eq : ∀ s ∈ Icc 0 finish, critical kernel8 (f s) = axis8 s := by
    intro s hs
    exact Prod.ext rfl (Prod.ext (h s hs).2 (liftZero (m hs)))
  obtain ⟨g,sec,agree⟩ := extend finishPos cf eq (fun s hs ↦ nonsingularRect8 WideTime.path (d s hs))
  refine ⟨g,sec,?_,?_,?_⟩
  · intro s hs
    rw [agree hs]
    exact d s hs
  · intro s hs
    unfold size8
    rw [agree hs]
    rfl
  intro s hs
  unfold size8
  rw [agree hs]
  exact (h s hs).2

end
end Domino.Motif.Eight.Trajectory
