module

public import Growth1324.Lower.Analytic.Slope.Packed.Line.OneStep

/-! # Every exact row at the line, and the stopped row of a label

`kid_line` and `runs_line` take anchors from the red root (`m.r = true`). `stop_line` describes the row that
`atDepth` returns at a depth. The recursion in `Growth1324.Lower.Analytic.Slope.Packed.ExactRows.AllSuffixes` does not cover the line site. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial
open Trajectory (actual axisLine)
open Checker.Direct.Cuts (nodes)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. Relations at the line -/

/-- One curve of vectors at the line, when that site is in use. Value and slope at the marker. -/
def LRel (m : Use) (q : Quad) (A : ℝ → Six) : Prop :=
  m.l = true → VecRel (Rel 2 2 actual.marker) q.l (lift A)

/-- What the constants of the line site must enclose. -/
structure LineEnv (E : Env) : Prop where
  kit : KitRel 2 actual.marker E.l
  unit : VecRel (Rel 2 2 actual.marker) E.l.unit (lift fun y ↦ (rowL none .nil y).K)
  tpure : VecRel (Rel 2 2 actual.marker) E.l.tpure (lift fun y ↦ (rowL none .nil y).A.scale τ)
  inv : Rel 2 2 actual.marker E.l.idiv fun y ↦ (redDiv τ y)⁻¹

/-- The empty label at a depth, read as a record. A missing record proves nothing. -/
def LineNils (E : Env) : Prop := ∀ d < 5, ∀ q, E.nils[d]? = some q →
  VecRel (Rel 2 2 actual.marker) q.l (lift fun y ↦ (rowL (some d) .nil y).A.scale τ)

structure LStep (m : Use) (k : Option ℕ) (u : Forest) (e : Step) : Prop where
  W : LRel m e.W fun y ↦ (rowL k u y).W
  T : LRel m e.T fun y ↦ (rowL k u y).A.scale τ

structure LKid (m : Use) (u : Forest) (e : Kid) : Prop where
  K : LRel m e.K fun y ↦ (rowL none u y).K
  T : LRel m e.T fun y ↦ (rowL none u y).A.scale τ

theorem LRel.mono {m m' : Use} {q : Quad} {A : ℝ → Six} (h : LRel m q A) (hl : m'.l = true → m.l = true) :
    LRel m' q A := fun e ↦ h (hl e)

theorem part_l {E : Env} {get : Kit → List (Four × V6)} (K : Keys E get) (f : Four) :
    part Quad.l (tests E get f) = look f (get E.l) := by
  obtain ⟨a,b,c⟩ := K f
  unfold tests
  cases hr : look f (get E.r) <;> cases hf : look f (get E.f) <;> cases hd : look f (get E.d) <;>
    cases hl : look f (get E.l) <;> simp_all [part]

section Steps
variable (P : PackLaws) {S : Sites} {E : Env} (R : EnvRel S E) (H : LineEnv E) (m : Use)

section One
include P H

/-- One step at the line, from the anchor that the same step has found. -/
theorem step_line {k : Option ℕ} {a c : Forest} {anch : Pk} {C A : Quad} {r : ℝ}
    (hb : Rel 1 1 r (step E m anch C A).b fun _ ↦ anchored k false (.node c a) τ)
    (hA : LRel m A fun y ↦ (rowL k a y).A.scale τ) (hC : LRel m C fun y ↦ (rowL none c y).K) :
    LStep m k (.node c a) (step E m anch C A) := by
  rw [step_eq] at hb ⊢
  have W : LRel m (on m E fun z g ↦ catV z.p (g A) (g C)) fun y ↦ (rowL k (.node c a) y).W := by
    intro h
    simp only [on,h,Bool.cond_true]
    exact join_line P H.kit le_rfl (hA h) (hC h)
  refine ⟨W,fun h ↦ ?_⟩
  have w := W h
  dsimp only at hb ⊢
  rw [h,Bool.cond_true]
  exact vec_near P (state_line P H.kit le_rfl H.inv w hb) (.of_eq (funext fun y ↦ by rw [rowL_A]))
end One

section Parent
include P R H

theorem parentQ_line {k : Option ℕ} {a c : Forest} {W A : Quad}
    (hW : LRel m W fun y ↦ (rowL k (.node c a) y).W) (hA : LRel m A fun y ↦ (rowL k a y).A.scale τ) :
    LRel m (parentQ E m W A (tests E Kit.last (uFour false c))
      (tests E Kit.whole (labelFour k false (.node c a)))) fun y ↦ (rowL k (.node c a) y).K := by
  intro h
  unfold parentQ
  rw [strictQ_eq]
  simp only [on,h,Bool.cond_true]
  rw [part_l R.last,part_l R.whole]
  have t := vec_tight P (parent_line P H.kit le_rfl (hW h) (hA h) (H.kit.last _ _) (H.kit.whole _ _ _))
  rw [← H.kit.p] at t
  exact t

/-- With the red root enabled, `kid` satisfies the line relation for each inner label with fewer than `S.n` nodes. -/
theorem kid_line (h : m.r = true) (u : Forest) (lt : nodes u < S.n) : LKid m u (kid E m u) := by
  induction u with
  | nil => exact ⟨fun _ ↦ H.unit,fun _ ↦ H.tpure⟩
  | node c a ic ia =>
    have hn : nodes (.node c a) = nodes c+nodes a+1 := rfl
    have la : nodes a < S.n := by omega
    have lc : nodes c < S.n := by omega
    have B := step_rel P R m (anch := .nil) (fun _ ↦ lt) (fun z ↦ by rw [h] at z; cases z)
      (kid_rel P R m h a la).T (kid_rel P R m h c lc).K
    have L := step_line P H m B.b (ia la).T (ic lc).K
    have K := parentQ_line P R H m (k := none) (a := a) (c := c) L.W (ia la).T
    rw [labelFour_none] at K
    rw [kid_node]
    exact ⟨K,L.T⟩

theorem roots_line (h : m.r = true) (u : Forest) (lt : nodes u < S.n) :
    ∀ a ∈ rootsOf E m u, LRel m a.C fun y ↦ (rowL none a.c y).K := by
  induction u with
  | nil => exact fun _ h ↦ (List.not_mem_nil h).elim
  | node c a _ ia =>
    have hn : nodes (.node c a) = nodes c+nodes a+1 := rfl
    intro x hx
    rw [roots_node] at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (kid_line P R H m h c (by omega)).K
    exact ia (by omega) x hx
end Parent

/-! ## 2. The suffixes of a label -/

/-- The suffixes of a list of roots at the line, the longest first. -/
def LTails (m : Use) (k : Option ℕ) : List Root1 → List Step → Prop
  | [], [] => True
  | a :: l, e :: r => LStep m k (forestOf (a :: l)) e ∧ LTails m k l r
  | _, _ => False

section Runs
include P R H

theorem runs_line (h : m.r = true) {k : Option ℕ} {nilT : Quad}
    (hN : QRel S m 1 nilT fun y ↦ (stateA k false .nil y τ).scale τ)
    (hL : LRel m nilT fun y ↦ (rowL k .nil y).A.scale τ) (l : List Root1)
    (hl : ∀ a ∈ l, QRel S m (nodes a.c) a.C fun y ↦ stateK none false a.c y τ)
    (hc : ∀ a ∈ l, LRel m a.C fun y ↦ (rowL none a.c y).K)
    (lt : nodes (forestOf l) < S.n) : ∀ bs, LTails m k l (runs E m nilT l bs) := by
  induction l with
  | nil => exact fun _ ↦ trivial
  | cons a l ih =>
    intro bs
    have hn : nodes (forestOf (a :: l)) = nodes a.c+nodes (forestOf l)+1 := rfl
    have s := runs_rel P R m h hN (a :: l) hl lt bs
    have t := ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx)) (fun x hx ↦ hc x (List.mem_cons_of_mem a hx))
      (by omega) bs.tail
    have C := hc a List.mem_cons_self
    unfold runs at s ⊢
    cases l with
    | nil => exact ⟨step_line P H m s.1.b hL C,trivial⟩
    | cons b l =>
      cases e : runs E m nilT (b :: l) bs.tail with
      | nil =>
        rw [e] at t
        exact t.elim
      | cons e' r =>
        rw [e] at s t
        exact ⟨step_line P H m s.1.b t.1.T C,t⟩
end Runs

/-! ## 3. The stopped row -/

/-- `t * A` of the first proper suffix. The empty label stands behind the last root. -/
def headT (nilT : Quad) : List Step → Quad
  | [] => nilT
  | e :: _ => e.T

theorem headT_eq (nilT : Quad) (r : List Step) : (r.map Step.T ++ [nilT]).headD nilT = headT nilT r := by
  cases r <;> rfl

theorem LTails.tail {m : Use} {k : Option ℕ} {nilT : Quad} (hL : LRel m nilT fun y ↦ (rowL k .nil y).A.scale τ) :
    ∀ {l : List Root1} {r : List Step}, LTails m k l r →
      LRel m (headT nilT r) fun y ↦ (rowL k (forestOf l) y).A.scale τ
  | [], [], _ => hL
  | _ :: _, _ :: _, t => t.1.T
  | [], _ :: _, t => t.elim
  | _ :: _, [], t => t.elim

/-- The stopped row of `atDepth`, for a label with first root `a`. `s` is its first step and `r` are the others. -/
def stopRow (E : Env) (a : Root1) (l : List Root1) (nilT : Quad) (s : Step) (r : List Step) (d : ℕ) : V6 :=
  strictV (also E.l (more E.l (scaleV E.l.p E.l.x s.W.l) (headT nilT r).l
    (part Quad.l (tests E Kit.last (uFour false a.c))))
      (part Quad.l (tests E Kit.whole (labelFour (some d) false (forestOf (a :: l))))))

section Stop
include P R H

/-- THE STOPPED ROW: value and slope at the marker of the actual exact parent at depth `d`. -/
theorem stop_line (hl : m.l = true) {d : ℕ} {nilT : Quad} {a : Root1} {l : List Root1} {s : Step} {r : List Step}
    (hL : LRel m nilT fun y ↦ (rowL (some d) .nil y).A.scale τ) (t : LTails m (some d) (a :: l) (s :: r)) :
    VecRel (Rel 2 2 actual.marker) (stopRow E a l nilT s r d)
      (lift fun y ↦ (rowL (some d) (forestOf (a :: l)) y).K) := by
  unfold stopRow
  rw [strictV_eq,part_l R.last,part_l R.whole]
  exact parent_line P H.kit le_rfl (t.1.W hl) (LTails.tail hL t.2 hl) (H.kit.last _ _) (H.kit.whole _ _ _)
end Stop
end Steps

end
end Domino.Motif.Eight.Arith.Pack
