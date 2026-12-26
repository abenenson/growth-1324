module

public import Growth1324.Lower.Analytic.Kernel.Elimination

/-! # Smoothness of the root and the two source vectors -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : E} {s t : E → ℝ}

theorem root_smooth (ht : ContDiffAt ℝ 3 t z) (lo : 0 ≤ t z) (hi : t z ≤ 1/5) :
    ContDiffAt ℝ 3 (fun y ↦ v (t y)) z := by
  have nz : chosen.U (t z) + Real.sqrt (disc (t z)) ≠ 0 := by
    intro e
    have h := (v_bounds lo hi).1
    simp [v,e] at h
  have d : ContDiffAt ℝ 3 (fun y ↦ disc (t y)) z := by
    unfold disc U L
    fun_prop
  exact contDiffAt_const.div ((show ContDiffAt ℝ 3 (fun y ↦ chosen.U (t y)) z by
    unfold U
    fun_prop).add (d.sqrt (disc_pos lo hi).ne')) nz

theorem u_smooth (ht : ContDiffAt ℝ 3 t z) (lo : 0 ≤ t z) (hi : t z ≤ 1/5) :
    ContDiffAt ℝ 3 (fun y ↦ u (t y)) z := by
  have h := root_smooth ht lo hi
  have hp : 0 ≤ p (t z) := mul_nonneg (mul_nonneg lo x_pos.le) (v_bounds lo hi).1.le
  exact h.div (contDiffAt_const.add ((ht.mul contDiffAt_const).mul h))
    (by change 1+p (t z) ≠ 0; linarith)

theorem pure_smooth (hs : ContDiffAt ℝ 3 s z) (ht : ContDiffAt ℝ 3 t z)
    (sm : s z ≤ 1) (lo : 0 ≤ t z) (hi : t z ≤ 1/5) :
    ContDiffAt ℝ 3 (fun y ↦ pureValue (s y) (t y)) z := by
  have l : ContDiffAt ℝ 3 (fun y ↦ chosen.L (t y)) z := by
    unfold L
    fun_prop
  have r := ((ht.mul l).mul (root_smooth ht lo hi)).mul hs
  exact (u_smooth ht lo hi).div (contDiffAt_const.sub r) (k_bound lo hi sm).ne'

theorem cut_smooth (hs : ContDiffAt ℝ 3 s z) (ht : ContDiffAt ℝ 3 t z)
    (sm : s z ≤ 1) (lo : 0 ≤ t z) (hi : t z ≤ 1/5) :
    ContDiffAt ℝ 2 (fun y ↦ cutValue (s y) (t y)) z := by
  let F := fun y r ↦ r * pureValue (s y) r
  have f : ContDiffAt ℝ 3 (Function.uncurry F) (z,t z) :=
    contDiffAt_snd.mul (pure_smooth (hs.comp _ contDiffAt_fst) contDiffAt_snd sm lo hi)
  have j : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ (F y) (t y)) z :=
    ContDiffAt.fderiv (f := F) f (ht.of_le (by norm_num)) (by norm_num)
  exact j.clm_apply (contDiffAt_const (c := (1 : ℝ)))

structure SmoothSix (z : E) (A : E → Six) : Prop where
  empty : ContDiffAt ℝ 2 (fun y ↦ (A y).empty) z
  single : ContDiffAt ℝ 2 (fun y ↦ (A y).single) z
  val : ContDiffAt ℝ 2 (fun y ↦ (A y).val) z
  l : ContDiffAt ℝ 2 (fun y ↦ (A y).l) z
  tree : ContDiffAt ℝ 2 (fun y ↦ (A y).tree) z
  ll : ContDiffAt ℝ 2 (fun y ↦ (A y).ll) z

variable {A B : E → Six}

theorem smooth_unit : SmoothSix z (fun _ ↦ unitSix) := by
  constructor <;> exact contDiffAt_const

theorem SmoothSix.plus (a : SmoothSix z A) (b : SmoothSix z B) :
    SmoothSix z (fun y ↦ (A y).plus (B y)) := by
  exact ⟨a.empty.add b.empty, a.single.add b.single, a.val.add b.val, a.l.add b.l,
    a.tree.add b.tree, a.ll.add b.ll⟩

theorem SmoothSix.scale (a : SmoothSix z A) (h : ContDiffAt ℝ 2 t z) :
    SmoothSix z (fun y ↦ (A y).scale (t y)) := by
  exact ⟨h.mul a.empty, h.mul a.single, h.mul a.val, h.mul a.l, h.mul a.tree, h.mul a.ll⟩

theorem SmoothSix.cat (a : SmoothSix z A) (b : SmoothSix z B) :
    SmoothSix z (fun y ↦ (A y).cat (B y)) := by
  exact ⟨a.empty.mul b.empty, (a.empty.mul b.single).add (a.single.mul b.empty),
    a.val.mul b.val, (a.l.mul b.empty).add (a.val.mul b.l),
    (a.tree.mul b.empty).add (a.val.mul b.tree),
    ((a.ll.mul b.empty).add (a.l.mul b.single)).add (a.val.mul b.ll)⟩

theorem SmoothSix.withStart (a : SmoothSix z A) (h : ContDiffAt ℝ 2 t z) (c : ℝ) :
    SmoothSix z (fun y ↦ Six.withStart c (t y) (A y)) := by
  exact ⟨contDiffAt_const.add (h.mul a.empty), h.mul a.single,
    contDiffAt_const.add (h.mul a.val), h.mul a.l, h.mul a.tree, h.mul a.ll⟩

theorem SmoothSix.restore (a : SmoothSix z A) (h : ContDiffAt ℝ 2 t z)
    (f : ContDiffAt ℝ 2 s z) :
    SmoothSix z (fun y ↦ Eight.restore (t y) (s y) (A y)) := by
  have l := a.l.add (h.mul f)
  exact ⟨a.empty, a.single.add (h.mul a.empty), f, l,
    a.tree.add ((h.mul contDiffAt_const).mul l), a.ll.add (h.mul l)⟩

theorem source_smooth (hs : ContDiffAt ℝ 3 s z) (ht : ContDiffAt ℝ 3 t z)
    (sm : s z ≤ 1) (lo : 0 ≤ t z) (hi : t z ≤ 1/5) :
    SmoothSix z (fun y ↦ lastSix (s y) (t y)) ∧
    SmoothSix z (fun y ↦ wholeSix (s y) (t y)) := by
  have h : ContDiffAt ℝ 2 t z := ht.of_le (by norm_num)
  have a := smooth_unit.restore h ((pure_smooth hs ht sm lo hi).of_le (by norm_num))
  have b := a.scale h
  have c := b.restore h (h.mul (cut_smooth hs ht sm lo hi))
  have d := ((a.cat b).scale (contDiffAt_const (c := chosen.y))).withStart h 0
  exact ⟨(((smooth_unit.scale contDiffAt_const).plus (b.scale contDiffAt_const)).plus
    (d.scale contDiffAt_const)).plus ((c.scale h).scale contDiffAt_const),
    (a.cat ((smooth_unit.scale contDiffAt_const).plus (b.scale contDiffAt_const))).plus
      (c.cat (smooth_unit.scale contDiffAt_const))⟩

end
end Domino.Motif.Eight
