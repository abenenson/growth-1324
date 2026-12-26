module

public import Growth1324.Lower.Analytic.Kernel.SmoothSources

/-! # Smoothness and the open domain of the recovered kernel -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : E} {s t : E → ℝ}

variable {b q r a c : E → ℝ}

theorem simple_smooth (ht : ContDiffAt ℝ 2 t z) (hb : ContDiffAt ℝ 2 b z) :
    ContDiffAt ℝ 2 (fun y ↦ simpleDen (t y) (b y)) z := by
  exact contDiffAt_const.sub ((ht.mul hb).mul contDiffAt_const)

theorem simpleQ_smooth (ht : ContDiffAt ℝ 2 t z) (hb : ContDiffAt ℝ 2 b z)
    (hs : ContDiffAt ℝ 2 s z) (hc : ContDiffAt ℝ 2 c z)
    (nz : simpleDen (t z) (b z) ≠ 0) :
    ContDiffAt ℝ 2 (fun y ↦ simpleQ (t y) (b y) (s y) (c y)) z := by
  exact (contDiffAt_const.add (ht.mul ((hb.mul hs).add hc))).div (simple_smooth ht hb) nz

theorem coupled_smooth (ht : ContDiffAt ℝ 2 t z) (hb : ContDiffAt ℝ 2 b z)
    (hq : ContDiffAt ℝ 2 q z) (hs : ContDiffAt ℝ 2 s z) :
    ContDiffAt ℝ 2 (fun y ↦ coupledDen (t y) (b y) (q y) (s y)) z := by
  exact ((contDiffAt_const.sub (ht.mul hq)).mul (simple_smooth ht hb)).sub
    (((ht.mul hb).mul ht).mul ((contDiffAt_const.mul hq).add hs))

theorem solveA_smooth (ht : ContDiffAt ℝ 2 t z) (hb : ContDiffAt ℝ 2 b z)
    (hq : ContDiffAt ℝ 2 q z) (hs : ContDiffAt ℝ 2 s z)
    (nz : coupledDen (t z) (b z) (q z) (s z) ≠ 0)
    (hr : ContDiffAt ℝ 2 r z) (hc : ContDiffAt ℝ 2 c z) :
    ContDiffAt ℝ 2 (fun y ↦ solveA (t y) (b y) (q y) (s y) (r y) (c y)) z := by
  exact (((simple_smooth ht hb).mul hr).add ((ht.mul hb).mul hc)).div
    (coupled_smooth ht hb hq hs) nz

theorem solveQ_smooth (ht : ContDiffAt ℝ 2 t z) (hb : ContDiffAt ℝ 2 b z)
    (hq : ContDiffAt ℝ 2 q z) (hs : ContDiffAt ℝ 2 s z)
    (nz : coupledDen (t z) (b z) (q z) (s z) ≠ 0)
    (hr : ContDiffAt ℝ 2 r z) (hc : ContDiffAt ℝ 2 c z) :
    ContDiffAt ℝ 2 (fun y ↦ solveQ (t y) (b y) (q y) (s y) (r y) (c y)) z := by
  exact (((contDiffAt_const.sub (ht.mul hq)).mul hc).add
    ((ht.mul ((contDiffAt_const.mul hq).add hs)).mul hr)).div (coupled_smooth ht hb hq hs) nz

theorem recovered_smooth {Z C : E → Six}
    (ht : ContDiffAt ℝ 2 t z) (he : ContDiffAt ℝ 2 b z) (ha : ContDiffAt ℝ 2 a z)
    (l : SmoothSix z Z) (w : SmoothSix z C)
    (safe : Safe (t z) (b z) (a z) (Z z) (C z)) :
    SmoothSix z (fun y ↦ recovered (t y) (b y) (a y) (Z y) (C y)) ∧
    ∀ᶠ y in 𝓝 z, Safe (t y) (b y) (a y) (Z y) (C y) := by
  obtain ⟨e,v,j,d⟩ := safe
  have q := simpleQ_smooth ht he l.empty w.empty e
  have f := simpleQ_smooth ht ha l.val w.val v
  have i := solveQ_smooth ht he q l.empty j (ht.mul he)
    (ht.mul ((he.mul l.single).add w.single))
  have m := solveA_smooth ht ha q l.empty d (ht.mul ha) (ht.mul ((ha.mul l.l).add w.l))
  have n := (ht.mul (contDiffAt_const (c := chosen.y))).mul m
  have g := solveA_smooth ht ha q l.empty d n (ht.mul ((ha.mul l.tree).add w.tree))
  have h := solveA_smooth ht ha q l.empty d (((ht.mul m).mul i).add (ht.mul m))
    (ht.mul (((m.mul (((contDiffAt_const (c := chosen.x)).mul i).add l.single)).add
      (ha.mul l.ll)).add w.ll))
  refine ⟨⟨contDiffAt_const,contDiffAt_const,contDiffAt_const.add (ht.mul (ha.mul f)),
    m.sub (ht.mul ha),g.sub n,h.sub (ht.mul m)⟩,?_⟩
  exact ((simple_smooth ht he).continuousAt.eventually_ne e).and
    (((simple_smooth ht ha).continuousAt.eventually_ne v).and
      (((coupled_smooth ht he q l.empty).continuousAt.eventually_ne j).and
        ((coupled_smooth ht ha q l.empty).continuousAt.eventually_ne d)))

theorem SmoothSix.linear {W : E → Six} (h : SmoothSix z W)
    (hs : ContDiffAt ℝ 2 s z) (ht : ContDiffAt ℝ 2 t z) :
    ContDiffAt ℝ 2 (fun y ↦ chosen.J (s y) (t y) (W y)) z := by
  have l : ContDiffAt ℝ 2 (fun y ↦ chosen.dl (s y) (t y)) z := by
    unfold dl dt dll leafExtra treeExtra twoExtra
    fun_prop
  have d : ContDiffAt ℝ 2 (fun y ↦ chosen.dt (s y) (t y)) z := by
    unfold dt treeExtra
    fun_prop
  have m : ContDiffAt ℝ 2 (fun y ↦ chosen.dll (s y) (t y)) z := by
    unfold dll twoExtra
    fun_prop
  exact ((h.val.add (l.mul h.l)).add (d.mul h.tree)).add (m.mul h.ll)
/-- For `s ≤ 1` and `0 ≤ t ≤ 1/5`, safety persists locally and gives two continuous derivatives of `kernel8` at the point. -/
theorem kernel8_smooth {x : Point}
    (sm : x.1 ≤ 1) (lo : 0 ≤ x.2.1) (hi : x.2.1 ≤ 1/5) (safe : safeAt x.1 x.2.1 x.2.2) :
    ContDiffAt ℝ 2 kernel8 x ∧ ∀ᶠ y : Point in 𝓝 x, safeAt y.1 y.2.1 y.2.2 := by
  have hs : ContDiffAt ℝ 3 (fun y : Point ↦ y.1) x := contDiffAt_fst
  have ht : ContDiffAt ℝ 3 (fun y : Point ↦ y.2.1) x := contDiffAt_snd.fst
  have ha : ContDiffAt ℝ 2 (fun y : Point ↦ y.2.2) x := contDiffAt_snd.snd
  have ht' : ContDiffAt ℝ 2 (fun y : Point ↦ y.2.1) x := ht.of_le (by norm_num)
  obtain ⟨l,w⟩ := source_smooth hs ht sm lo hi
  obtain ⟨f,g⟩ := recovered_smooth ht' ((u_smooth ht lo hi).of_le (by norm_num)) ha l w safe
  have j : ContDiffAt ℝ 2 (fun y : Point ↦ chosen.H y.1 y.2.1) x := by
    unfold H dl dt dll leafExtra treeExtra twoExtra
    fun_prop
  exact ⟨(f.linear (hs.of_le (by norm_num)) ht').sub (j.mul ha),g⟩

theorem origin_kernel : OriginKernel kernel8 := by
  obtain ⟨k,l⟩ := kernel8_smooth (x := startPoint) (by norm_num [startPoint])
    le_rfl (by norm_num [startPoint]) (safe_axis 0 1)
  refine ⟨k,kernel8_axis,?_⟩
  have h : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), z.2 < 1/10 :=
    continuousAt_snd.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [lift_limit.eventually l,h] with z hz ht
  intro hs
  exact seed_regular.kernel8_value ⟨hs.1.trans hs.2,ht⟩ hs.1 hs.2.le
    (by linarith [hs.2]) (by change z.2 < 1/5; linarith) hz

/-- The scalar stationary equations pick out the actual sum germ.
No unmarked generating-function identity is required as an input. -/
theorem regular8 {T Y : ℝ → ℝ} {w : ℝ}
    (lim : Tendsto (fun s ↦ (s,T s,Y s)) (𝓝[>] 0) (𝓝 startPoint))
    (stat : ∀ᶠ s in 𝓝[>] 0, critical kernel8 (s,T s,Y s) = (s,0,0))
    (ha : ∀ x ∈ Ioo 0 w, AnalyticAt ℝ T x ∧ AnalyticAt ℝ Y x ∧ 0 < T x ∧ 0 < deriv T x) :
    Regular T Y w := by
  exact origin_kernel.regular lim stat ha

end
end Domino.Motif.Eight
