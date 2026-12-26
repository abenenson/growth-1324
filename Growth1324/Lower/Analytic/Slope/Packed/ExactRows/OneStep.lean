module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.SimpleZero

/-! # One step of the packed evaluator encloses one actual exact row

Three sites give anchors and exact states: the red root, the zero of the undepthed
divisor and the zero of the depthed divisor. `EnvRel` lists what their constants must enclose. The axis line and the
promoted rows are not covered. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-- Lengths and markers. The red root has length `n`. -/
structure Sites where
  n : ℕ
  nf : ℕ
  nd : ℕ
  f : ℝ
  d : ℝ

/-- Enclose the curve at active sites `r`, `f` and `d`, with `S.n-o` coefficients at `r`. The `l` flag is ignored. -/
structure QRel (S : Sites) (m : Use) (o : ℕ) (q : Quad) (A : ℝ → Six) : Prop where
  r : m.r = true → VecRel (Rel S.n (S.n-o) redAt) q.r (lift A)
  f : m.f = true → VecRel (Rel S.nf S.nf S.f) q.f (lift A)
  d : m.d = true → VecRel (Rel S.nd S.nd S.d) q.d (lift A)

/-- The empty label at a site. -/
structure NilRel (n : ℕ) (s : ℝ) (z : Kit) : Prop where
  unit : VecRel (Rel n n s) z.unit (lift fun y ↦ stateK none false .nil y τ)
  tpure : VecRel (Rel n n s) z.tpure (lift fun y ↦ (stateA none false .nil y τ).scale τ)

/-- The four sites list the same tests. -/
def Keys (E : Env) (get : Kit → List (Four × V6)) : Prop :=
  ∀ f, (look f (get E.f)).isSome = (look f (get E.r)).isSome ∧
    (look f (get E.d)).isSome = (look f (get E.r)).isSome ∧
      (look f (get E.l)).isSome = (look f (get E.r)).isSome

structure EnvRel (S : Sites) (E : Env) : Prop where
  one : E.one = par 1
  r : KitRel S.n redAt E.r
  f : KitRel S.nf S.f E.f
  d : KitRel S.nd S.d E.d
  nr : NilRel S.n redAt E.r
  nf : NilRel S.nf S.f E.f
  nd : NilRel S.nd S.d E.d
  mf : S.f ∈ Ioo 0 actual.marker
  md : S.d ∈ Ioo 0 actual.marker
  zf : redDiv τ S.f ≠ 0
  zd : redDiv τ S.d ≠ 0
  root : ∃ q : ℝ → ℝ, AnalyticAt ℝ q redAt ∧ q redAt ≠ 0 ∧
    (∀ᶠ y in 𝓝 redAt, redDiv τ y = (y-redAt)*q y) ∧ Rel S.n (S.n-1) redAt E.r.idiv fun y ↦ (q y)⁻¹
  vf : Rel S.nf S.nf S.f E.f.idiv fun y ↦ (redDiv τ y)⁻¹
  vd : Rel S.nd S.nd S.d E.d.idiv fun y ↦ (redDiv τ y)⁻¹
  last : Keys E Kit.last
  whole : Keys E Kit.whole

structure StepRel (S : Sites) (m : Use) (k : Option ℕ) (u : Forest) (e : Step) : Prop where
  b : Rel 1 1 redAt e.b fun _ ↦ anchored k false u τ
  W : QRel S m (nodes u) e.W fun y ↦ stateW k false u y τ
  T : QRel S m (nodes u+1) e.T fun y ↦ (stateA k false u y τ).scale τ

theorem strictQ_eq (q : Quad) : strictQ q = q := by
  simp only [strictQ,strictV_eq]

theorem step_eq (E : Env) (m : Use) (anch : Pk) (C A : Quad) : step E m anch C A =
    let W := on m E fun z g ↦ catV z.p (g A) (g C)
    let b := cond m.r (markOf E.one E.r (E.r.J W.r)) anch
    ⟨b,W,cond m.r (E.r.fill W.r (valueAtZero E.r E.r.idiv (E.r.J W.r) b)) zeroV,
      cond m.f (E.f.fill W.f (valueAt E.f E.f.idiv (E.f.J W.f) b)) zeroV,
      cond m.d (E.d.fill W.d (valueAt E.d E.d.idiv (E.d.J W.d) b)) zeroV,
      cond m.l (E.l.fill W.l (valueAt E.l E.l.idiv (E.l.J W.l) b)) zeroV⟩ := by
  simp only [step,strictQ_eq,Pk.strict_eq]

section Steps
variable (P : PackLaws) {S : Sites} {E : Env} (H : EnvRel S E) (m : Use)
include P H

/-- From the joined state, use `nodes u < S.n` when `r` is active and a supplied anchor otherwise. -/
theorem step_of {k : Option ℕ} {u : Forest} {anch : Pk} {C A : Quad} (lt : m.r = true → nodes u < S.n)
    (hb : m.r = false → Rel 1 1 redAt anch fun _ ↦ anchored k false u τ)
    (W : QRel S m (nodes u) (on m E fun z g ↦ catV z.p (g A) (g C)) fun y ↦ stateW k false u y τ) :
    StepRel S m k u (step E m anch C A) := by
  rw [step_eq]
  have b : Rel 1 1 redAt (cond m.r (markOf E.one E.r (E.r.J (on m E fun z g ↦ catV z.p (g A) (g C)).r)) anch)
      fun _ ↦ anchored k false u τ := by
    cases h : m.r with
    | false => exact hb h
    | true =>
      rw [Bool.cond_true,H.one]
      exact mark_rel P H.r (Nat.sub_pos_of_lt (lt h)) (Nat.sub_le _ _) (W.r h)
  refine ⟨b,W,fun h ↦ ?_,fun h ↦ ?_,fun h ↦ ?_⟩ <;> dsimp only <;> rw [h,Bool.cond_true]
  · obtain ⟨q,an,nz,e,hi⟩ := H.root
    have l := lt h
    rw [h,Bool.cond_true] at b
    refine state_rel P H.r (Nat.sub_le _ _) redAt_mem (vec_weaken P (W.r h) (by omega)) ?_
    exact zero_rel P H.r redAt_mem (m := S.n-(nodes u+1)) (by omega) an nz e
      (P.weaken hi (by omega)) (vec_weaken P (W.r h) (by omega)) b
  · exact state_rel P H.f le_rfl H.mf (W.f h) (value_rel P H.f le_rfl H.mf H.zf H.vf (W.f h) b)
  exact state_rel P H.d le_rfl H.md (W.d h) (value_rel P H.d le_rfl H.md H.zd H.vd (W.d h) b)

theorem step_rel {k : Option ℕ} {a c : Forest} {anch : Pk} {C A : Quad}
    (lt : m.r = true → nodes (.node c a) < S.n)
    (hb : m.r = false → Rel 1 1 redAt anch fun _ ↦ anchored k false (.node c a) τ)
    (hA : QRel S m (nodes a+1) A fun y ↦ (stateA k false a y τ).scale τ)
    (hC : QRel S m (nodes c) C fun y ↦ stateK none false c y τ) :
    StepRel S m k (.node c a) (step E m anch C A) := by
  have hn : nodes (.node c a) = nodes c+nodes a+1 := rfl
  refine step_of P H m lt hb ⟨fun h ↦ ?_,fun h ↦ ?_,fun h ↦ ?_⟩ <;> simp only [on,h,Bool.cond_true]
  · exact join_rel P H.r (Nat.sub_le _ _) redAt_mem (vec_weaken P (hA.r h) (by omega))
      (vec_weaken P (hC.r h) (by omega))
  · exact join_rel P H.f le_rfl H.mf (hA.f h) (hC.f h)
  exact join_rel P H.d le_rfl H.md (hA.d h) (hC.d h)

omit P H in
theorem part_tests {get : Kit → List (Four × V6)} (K : Keys E get) (f : Four) :
    part Quad.r (tests E get f) = look f (get E.r) ∧ part Quad.f (tests E get f) = look f (get E.f) ∧
      part Quad.d (tests E get f) = look f (get E.d) := by
  obtain ⟨a,b,c⟩ := K f
  unfold tests
  cases hr : look f (get E.r) <;> cases hf : look f (get E.f) <;> cases hd : look f (get E.d) <;>
    cases hl : look f (get E.l) <;> simp_all [part]

theorem parentQ_rel {k : Option ℕ} {a c : Forest} {W A : Quad}
    (hW : QRel S m (nodes (.node c a)) W fun y ↦ stateW k false (.node c a) y τ)
    (hA : QRel S m (nodes a+1) A fun y ↦ (stateA k false a y τ).scale τ) :
    QRel S m (nodes (.node c a)) (parentQ E m W A (tests E Kit.last (uFour false c))
      (tests E Kit.whole (labelFour k false (.node c a)))) fun y ↦ stateK k false (.node c a) y τ := by
  have hn : nodes (.node c a) = nodes c+nodes a+1 := rfl
  obtain ⟨lr,lf,ld⟩ := part_tests H.last (uFour false c)
  obtain ⟨wr,wf,wd⟩ := part_tests H.whole (labelFour k false (.node c a))
  unfold parentQ
  rw [strictQ_eq]
  refine ⟨fun h ↦ ?_,fun h ↦ ?_,fun h ↦ ?_⟩ <;> simp only [on,h,Bool.cond_true]
  · rw [lr,wr]
    exact parent_vec P H.r (Nat.sub_le _ _) redAt_mem (hW.r h) (vec_weaken P (hA.r h) (by omega))
      (May.weaken P (H.r.last _ _) (Nat.sub_le _ _)) (May.weaken P (H.r.whole _ _ _) (Nat.sub_le _ _))
  · rw [lf,wf]
    exact parent_vec P H.f le_rfl H.mf (hW.f h) (hA.f h) (H.f.last _ _) (H.f.whole _ _ _)
  rw [ld,wd]
  exact parent_vec P H.d le_rfl H.md (hW.d h) (hA.d h) (H.d.last _ _) (H.d.whole _ _ _)
end Steps

end
end Domino.Motif.Eight.Arith.Pack
