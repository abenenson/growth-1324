module

public import Growth1324.Lower.Markers.Branch.BranchSafety
public import Growth1324.Lower.Analytic.Turn.Graph.FrozenCrossing

/-! # Continuing the stationary germ through the certified rectangle -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Filter Topology Set
noncomputable section

/-- Only the equation at the origin is a germ. The graph and its domain
are independent data. Neither global stationarity nor rank is a field. -/
structure RectBranch (t y : ℝ → ℝ) (w : ℝ) : Prop where
  pos : 0 < w
  analytic : ∀ s ∈ Icc 0 w, AnalyticAt ℝ t s ∧ AnalyticAt ℝ y s
  box : ∀ s ∈ Icc 0 w, (s,t s,y s) ∈ rect
  germ : ∀ᶠ s in 𝓝 0, critical kernel8 (s,t s,y s) = (s,0,0)

variable {t y : ℝ → ℝ} {w D s : ℝ}

theorem RectBranch.stationary (h : RectBranch t y w) :
    ∀ s ∈ Icc 0 w, critical kernel8 (s,t s,y s) = (s,0,0) := by
  have a : AnalyticOnNhd ℝ (fun r ↦ critical kernel8 (r,t r,y r)) (Icc 0 w) := by
    intro r hr
    obtain ⟨b,c⟩ := h.analytic r hr
    have g : AnalyticAt ℝ (fun x ↦ ((x,t x,y x) : Point)) r := analyticAt_id.prod (b.prod c)
    exact AnalyticAt.comp (f := fun x ↦ ((x,t x,y x) : Point)) (x := r)
      (criticalAnalytic8 (h.box r hr)) g
  have line : AnalyticOnNhd ℝ axis8 (Icc 0 w) := fun _ _ ↦ analyticAt_id.prod analyticAt_const
  have e := a.eqOn_of_preconnected_of_eventuallyEq line isPreconnected_Icc
    (left_mem_Icc.mpr h.pos.le) h.germ
  exact fun _ hr ↦ e hr

/-- The derivative argument uses only the rectangle fact. -/
theorem kernel_of_box (b : (s,t s,y s) ∈ rect) :
    DifferentiableAt ℝ kernel8 (s,t s,y s) :=
  (Short.originalAnalytic b).differentiableAt

theorem RectBranch.turn (h : RectBranch t y w) (t0 : t 0 = 0) (y0 : y 0 = 1)
    (up : ∀ x ∈ Ioo 0 w, 0 < deriv t x) (flat : deriv t w = 0) (slope : deriv y w = D) :
    Turn t y w D := by
  have left := left_mem_Icc.mpr h.pos.le
  have right := right_mem_Icc.mpr h.pos.le
  obtain ⟨a,b⟩ := h.analytic w right
  have box := h.box w right
  have mono : StrictMonoOn t (Icc 0 w) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx ↦ (h.analytic x hx).1.continuousAt.continuousWithinAt) ?_
    rwa [interior_Icc]
  refine ⟨?_,?_,fun x hx ↦ h.stationary x (Ioo_subset_Icc_self hx),h.pos,
    box.2.1.trans (by norm_num),time_hi (time_mem box),safe_rect.safe box,?_,?_⟩
  · obtain ⟨l,r⟩ := h.analytic 0 left
    have c := (continuousAt_id (x := (0 : ℝ))).prodMk
      (l.continuousAt.prodMk r.continuousAt)
    simpa only [startPoint,id_eq,t0,y0] using c.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  · intro x hx
    obtain ⟨l,r⟩ := h.analytic x (Ioo_subset_Icc_self hx)
    exact ⟨l,r,t0 ▸ mono left (Ioo_subset_Icc_self hx) hx.1,up x hx⟩
  · rw [← flat]
    exact a.differentiableAt.hasDerivAt.hasDerivWithinAt
  · rw [← slope]
    exact b.differentiableAt.hasDerivAt.hasDerivWithinAt

theorem Track.rectBranch {g : ℝ → Point} (h : Track g) (pos : 0 < w) (hw : w ≤ finish) :
    RectBranch (size8 g) (value8 g) w := by
  have sub : Icc 0 w ⊆ Icc 0 finish := Icc_subset_Icc le_rfl hw
  refine ⟨pos,fun _ hx ↦ h.sec.pair (sub hx),?_,?_⟩
  · intro x hx
    have b := domain_rect (h.box x (sub hx))
    exact ⟨⟨hx.1,b.1.2⟩,hx.2.trans (hw.trans geometry.2.2.2.2.1),b.2.2⟩
  filter_upwards [h.sec.eqn 0 (left_mem_Icc.mpr finishPos.le)] with x e
  have first := congrArg Prod.fst e
  have coords : g x = (x,size8 g x,value8 g x) := Prod.ext first rfl
  rw [← coords]
  exact e

theorem actual_rectBranch :
    RectBranch (size8 actual.curve) (value8 actual.curve) actual.marker :=
  actual.cert.track.rectBranch
    (lt_trans (by norm_num : (0:ℝ) < 2/5) (geometry.1.trans_lt actual.cert.marker.1))
    actual.cert.band.2

theorem actual_stat_diff :
    ∀ s ∈ Icc 0 actual.marker,
      critical kernel8 (s,size8 actual.curve s,value8 actual.curve s) = (s,0,0) ∧
      DifferentiableAt ℝ kernel8 (s,size8 actual.curve s,value8 actual.curve s) :=
  fun s hs ↦ ⟨actual_rectBranch.stationary s hs,kernel_of_box (actual_rectBranch.box s hs)⟩

/-- The signed first-crossing data supply the initial values, rise and
tangent. The stationary field itself is constructed by continuation. -/
theorem rebuilt_turn :
    Turn (size8 actual.curve) (value8 actual.curve) actual.marker actual.slope :=
  actual_rectBranch.turn (by rw [size8,actual.cert.start]; rfl)
    (by rw [value8,actual.cert.start]; rfl) actual.cert.first.1
    actual.cert.tangent.1 actual.cert.tangent.2

theorem actual_branch_safety :
    (∀ s ∈ Ioo 0 actual.marker, safeAt s (size8 actual.curve s) (value8 actual.curve s)) ∧
    chosen.x * actual.point.2.1 * (1 + k actual.point.2.1) * actual.point.2.2 < 1 ∧
    0 < (fullBlock actual.point).den (actual.point.2.1 * actual.point.2.2) :=
  ⟨rebuilt_turn.branch_safe,rebuilt_turn.full_pivot,rebuilt_turn.full_block_den_pos⟩

end
end Domino.Motif.Eight.Trajectory
