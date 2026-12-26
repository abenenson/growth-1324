module

public import Growth1324.Lower.Analytic.Endpoint.SiteDerivatives

/-! # Selecting the first flat point of an analytic stationary branch -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {T Y : ℝ → ℝ} {a b : ℝ}

/-- For a continuous function positive at the left end and negative at the right, the first nonpositive point is an interior zero. -/
theorem first_zero {g : ℝ → ℝ} (ab : a ≤ b) (cont : ContinuousOn g (Icc a b))
    (pos : 0 < g a) (neg : g b < 0) :
    ∃ w ∈ Ioo a b, g w = 0 ∧ ∀ x ∈ Ico a w, 0 < g x := by
  have cl : IsClosed {x ∈ Icc a b | g x ≤ 0} :=
    isClosed_Icc.isClosed_le cont continuousOn_const
  have cp := (isCompact_Icc (a := a) (b := b)).of_isClosed_subset cl (fun _ h ↦ h.1)
  obtain ⟨w,⟨hw,le⟩,low⟩ := cp.exists_isLeast ⟨b,right_mem_Icc.mpr ab,neg.le⟩
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc' hw.1
    (cont.mono (Icc_subset_Icc le_rfl hw.2)) (show 0 ∈ Icc (g w) (g a) from ⟨le,pos.le⟩)
  have wz : w ≤ z := low ⟨⟨hz.1,hz.2.trans hw.2⟩,e.le⟩
  have eq : g w = 0 := (congrArg g (wz.antisymm hz.2)).trans e
  refine ⟨w,⟨hw.1.lt_of_ne ?_,hw.2.lt_of_ne ?_⟩,eq,?_⟩
  · exact fun h ↦ pos.ne ((congrArg g h).trans eq).symm
  · exact fun h ↦ neg.ne ((congrArg g h.symm).trans eq)
  intro x hx
  exact lt_of_not_ge fun h ↦ hx.2.not_ge (low ⟨⟨hx.1,hx.2.le.trans hw.2⟩,h⟩)

/-- Only two feedback blocks occur, independently of the number of depths. -/
theorem offSite_pair {w t y : ℝ} (sm : p t < w)
    (full : (frozenBlock none (w,t,y)).Pivots ∧ (frozenBlock none (w,t,y)).divisor w ≠ 0)
    (cut : (frozenBlock (some 0) (w,t,y)).Pivots ∧
      (frozenBlock (some 0) (w,t,y)).divisor w ≠ 0) : OffSite w t y := by
  exact ⟨sm,fun | none => full.1 | some _ => cut.1,fun | none => full.2 | some _ => cut.2⟩

/-- From a stationary graph and a derivative sign bracket to the physical turn.
No bound on the number or multiplicity of the zeros inside the bracket is needed. -/
theorem first_turn (ha : 0 < a) (ab : a ≤ b) (hb : b ≤ 1) (t0 : T 0 = 0) (y0 : Y 0 = 1)
    (graph : ∀ x ∈ Icc 0 b, AnalyticAt ℝ T x ∧ AnalyticAt ℝ Y x ∧
      critical kernel8 (x,T x,Y x) = (x,0,0))
    (rise : ∀ x ∈ Ioc 0 a, 0 < deriv T x) (fall : deriv T b < 0)
    (box : ∀ x ∈ Ioo a b, T x ≤ 1/5 ∧ safeAt x (T x) (Y x) ∧ OffSite x (T x) (Y x)) :
    ∃ w ∈ Ioo a b, Turn T Y w (deriv Y w) ∧ OffSite w (T w) (Y w) := by
  have cont : ContinuousOn (deriv T) (Icc a b) := fun x hx ↦
    (graph x ⟨ha.le.trans hx.1,hx.2⟩).1.deriv.continuousAt.continuousWithinAt
  obtain ⟨w,hw,eq,early⟩ := first_zero ab cont (rise a ⟨ha,le_rfl⟩) fall
  have wp := ha.trans hw.1
  have sub : Icc 0 w ⊆ Icc 0 b := Icc_subset_Icc le_rfl hw.2.le
  have up (x : ℝ) (hx : x ∈ Ioo 0 w) : 0 < deriv T x := by
    rcases le_total x a with h|h
    · exact rise x ⟨hx.1,h⟩
    exact early x ⟨h,hx.2⟩
  have mono : StrictMonoOn T (Icc 0 w) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx ↦ (graph x (sub hx)).1.continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    exact up
  obtain ⟨u,s,o⟩ := box w hw
  obtain ⟨t,y,_⟩ := graph w ⟨wp.le,hw.2.le⟩
  refine ⟨w,hw,⟨?_,?_,?_,wp,hw.2.le.trans hb,u,s,?_,
    y.differentiableAt.hasDerivAt.hasDerivWithinAt⟩,o⟩
  · obtain ⟨l,r,_⟩ := graph 0 (left_mem_Icc.mpr (ha.le.trans ab))
    have c := (continuousAt_id (x := (0 : ℝ))).prodMk
      (l.continuousAt.prodMk r.continuousAt)
    simpa only [startPoint,id_eq,t0,y0] using c.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  · intro x hx
    obtain ⟨l,r,_⟩ := graph x (sub (Ioo_subset_Icc_self hx))
    have z := mono (left_mem_Icc.mpr wp.le) (Ioo_subset_Icc_self hx) hx.1
    exact ⟨l,r,t0 ▸ z,up x hx⟩
  · exact fun x hx ↦ (graph x (sub (Ioo_subset_Icc_self hx))).2.2
  · exact eq ▸ t.differentiableAt.hasDerivAt.hasDerivWithinAt

end
end Domino.Motif.Eight
