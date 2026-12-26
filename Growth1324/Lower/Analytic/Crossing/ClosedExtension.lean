module

public import Growth1324.Lower.Analytic.Crossing.StationaryTube

/-! # Extending a continuous closed solution through both endpoints -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Set Filter Topology
noncomputable section

variable {a b : ℝ} {f : ℝ → Point}

/-- A local inverse agrees with the continuous choice on its relative neighborhood. -/
theorem localBranch (c : ContinuousOn f (Icc a b))
    (e : ∀ s ∈ Icc a b, critical kernel8 (f s) = axis8 s)
    (rank : ∀ s ∈ Icc a b, nonsingular8 (f s)) {s : ℝ} (hs : s ∈ Icc a b) :
    ∃ R : ℝ → Point, AnalyticAt ℝ R s ∧
      (∀ᶠ y in 𝓝 s, critical kernel8 (R y) = axis8 y) ∧
      ∀ᶠ y in 𝓝 s, y ∈ Icc a b → R y = f y := by
  obtain ⟨R,r,_,eq,inv⟩ := (rank s hs).inverse (e s hs)
  refine ⟨R,r,eq,eventually_nhdsWithin_iff.mp ?_⟩
  filter_upwards [(c s hs).eventually inv,self_mem_nhdsWithin] with y i h
  exact (i y (e y h)).symm

/-- Use the endpoint inverses only outside the interval. -/
theorem extend (ab : a < b) (c : ContinuousOn f (Icc a b))
    (e : ∀ s ∈ Icc a b, critical kernel8 (f s) = axis8 s)
    (rank : ∀ s ∈ Icc a b, nonsingular8 (f s)) :
    ∃ g, Section8 g a b ∧ EqOn g f (Icc a b) := by
  obtain ⟨L,l,leq,la⟩ := localBranch c e rank (left_mem_Icc.mpr ab.le)
  obtain ⟨R,r,req,rb⟩ := localBranch c e rank (right_mem_Icc.mpr ab.le)
  let g := fun y ↦ if y < a then L y else if b < y then R y else f y
  have agree : EqOn g f (Icc a b) := by
    intro y hy
    simp only [g,ite_eq_right (not_lt.mpr hy.1),ite_eq_right (not_lt.mpr hy.2)]
  have aux (s : ℝ) (hs : s ∈ Icc a b) :
      AnalyticAt ℝ g s ∧ ∀ᶠ y in 𝓝 s, critical kernel8 (g y) = axis8 y := by
    have glue {h : ℝ → Point} (an : AnalyticAt ℝ h s)
        (eq : ∀ᶠ y in 𝓝 s, critical kernel8 (h y) = axis8 y)
        (same : h =ᶠ[𝓝 s] g) :
        AnalyticAt ℝ g s ∧ ∀ᶠ y in 𝓝 s, critical kernel8 (g y) = axis8 y := by
      refine ⟨an.congr same,?_⟩
      filter_upwards [same,eq] with y hy ey
      rwa [← hy]
    rcases hs.1.eq_or_lt with h|ha
    · subst s
      apply glue l leq
      filter_upwards [la,Iio_mem_nhds ab] with y i u
      by_cases b' : y < a
      · simp only [g,ite_eq_left b']
      have m : y ∈ Icc a b := ⟨le_of_not_gt b',le_of_lt (show y < b from u)⟩
      exact (i m).trans (agree m).symm
    rcases hs.2.eq_or_lt with h|hb
    · subst s
      apply glue r req
      filter_upwards [rb,Ioi_mem_nhds ab] with y i u
      have ay : a < y := u
      by_cases b' : b < y
      · simp only [g,ite_eq_right ay.not_gt,ite_eq_left b']
      have m : y ∈ Icc a b := ⟨ay.le,le_of_not_gt b'⟩
      exact (i m).trans (agree m).symm
    obtain ⟨U,an,eq,i⟩ := localBranch c e rank hs
    apply glue an eq
    filter_upwards [i,Ioo_mem_nhds ha hb] with y k hy
    have m := Ioo_subset_Icc_self hy
    exact (k m).trans (agree m).symm
  refine ⟨g,⟨fun s hs ↦ (aux s hs).1,fun s hs ↦ (aux s hs).2,?_⟩,agree⟩
  intro s hs
  rw [agree hs]
  exact rank s hs

end
end Domino.Motif.Eight.Trajectory
