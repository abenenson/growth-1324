module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.OneStep

/-! # Every suffix of an exact label

`kid_rel` is the induction over inner labels. `runs_rel` is the statement for the
suffixes of a list of roots, at one depth or at none. `label_runs` is its form for the calls that `label` makes.
A label must have fewer vertices than the length of the series at the red root. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

structure KidRel (S : Sites) (m : Use) (u : Forest) (e : Kid) : Prop where
  K : QRel S m (nodes u) e.K fun y ↦ stateK none false u y τ
  T : QRel S m (nodes u+1) e.T fun y ↦ (stateA none false u y τ).scale τ

/-- Fewer sites. -/
theorem QRel.mono {S : Sites} {m m' : Use} {o : ℕ} {q : Quad} {A : ℝ → Six} (h : QRel S m o q A)
    (hr : m'.r = true → m.r = true) (hf : m'.f = true → m.f = true) (hd : m'.d = true → m.d = true) :
    QRel S m' o q A :=
  ⟨fun e ↦ h.r (hr e),fun e ↦ h.f (hf e),fun e ↦ h.d (hd e)⟩

/-- The suffixes of a list of roots with their steps, the longest first. -/
def Tails (S : Sites) (m : Use) (k : Option ℕ) : List Root1 → List Step → Prop
  | [], [] => True
  | a :: l, e :: r => StepRel S m k (forestOf (a :: l)) e ∧ Tails S m k l r
  | _, _ => False

/-- One unfolding of `kid`, without its matches. -/
theorem kid_node (E : Env) (m : Use) (c a : Forest) : kid E m (.node c a) =
    ⟨parentQ E m (step E m .nil (kid E m c).K (kid E m a).T).W (kid E m a).T (tests E Kit.last (uFour false c))
      (tests E Kit.whole (uFour false (.node c a))),(step E m .nil (kid E m c).K (kid E m a).T).T⟩ := by
  rw [kid]

theorem roots_node (E : Env) (m : Use) (c a : Forest) :
    rootsOf E m (.node c a) = ⟨c,(kid E m c).K⟩ :: rootsOf E m a := by
  rw [rootsOf]

section Labels
variable (P : PackLaws) {S : Sites} {E : Env} (H : EnvRel S E) (m : Use)
include P H

/-- The empty label at no depth. One order is lost at the red root, as for every completed state. -/
theorem nil_rel : KidRel S m .nil (kid E m .nil) :=
  ⟨⟨fun _ ↦ vec_weaken P H.nr.unit (Nat.sub_le _ _),fun _ ↦ H.nf.unit,fun _ ↦ H.nd.unit⟩,
    ⟨fun _ ↦ vec_weaken P H.nr.tpure (Nat.sub_le _ _),fun _ ↦ H.nf.tpure,fun _ ↦ H.nd.tpure⟩⟩

/-- Every inner label. The red root is in use, so no anchor has to be given. -/
theorem kid_rel (h : m.r = true) (u : Forest) (lt : nodes u < S.n) : KidRel S m u (kid E m u) := by
  induction u with
  | nil => exact nil_rel P H m
  | node c a ic ia =>
    have hn : nodes (.node c a) = nodes c+nodes a+1 := rfl
    have A := (ia (by omega)).T
    have C := (ic (by omega)).K
    have R := step_rel P H m (k := none) (anch := .nil) (fun _ ↦ lt) (fun z ↦ by rw [h] at z; cases z) A C
    have K := parentQ_rel P H m (k := none) R.W A
    rw [kid_node]
    exact ⟨K,R.T⟩

/-- EVERY SUFFIX OF AN EXACT LABEL, at one depth or at none. -/
theorem runs_rel (h : m.r = true) {k : Option ℕ} {nilT : Quad}
    (hN : QRel S m 1 nilT fun y ↦ (stateA k false .nil y τ).scale τ) (l : List Root1)
    (hl : ∀ a ∈ l, QRel S m (nodes a.c) a.C fun y ↦ stateK none false a.c y τ)
    (lt : nodes (forestOf l) < S.n) : ∀ bs, Tails S m k l (runs E m nilT l bs) := by
  induction l with
  | nil => exact fun _ ↦ trivial
  | cons a l ih =>
    intro bs
    have hn : nodes (forestOf (a :: l)) = nodes a.c+nodes (forestOf l)+1 := rfl
    have t := ih (fun x hx ↦ hl x (List.mem_cons_of_mem a hx)) (by omega) bs.tail
    have C := hl a List.mem_cons_self
    have go {A : Quad} (hA : QRel S m (nodes (forestOf l)+1) A fun y ↦ (stateA k false (forestOf l) y τ).scale τ) :
        StepRel S m k (forestOf (a :: l)) (step E m (bs.headD .nil) a.C A) :=
      step_rel P H m (fun _ ↦ lt) (fun z ↦ by rw [h] at z; cases z) hA C
    rw [runs]
    cases l with
    | nil => exact ⟨go hN,trivial⟩
    | cons b l =>
      cases e : runs E m nilT (b :: l) bs.tail with
      | nil =>
        rw [e] at t
        exact False.elim t
      | cons e' r =>
        rw [e] at t
        exact ⟨go (And.left t).T,t⟩

theorem roots_rel (h : m.r = true) (u : Forest) (lt : nodes u < S.n) : forestOf (rootsOf E m u) = u ∧
    ∀ a ∈ rootsOf E m u, QRel S m (nodes a.c) a.C fun y ↦ stateK none false a.c y τ := by
  induction u with
  | nil => exact ⟨rfl,fun _ h ↦ (List.not_mem_nil h).elim⟩
  | node c a _ ia =>
    have hn : nodes (.node c a) = nodes c+nodes a+1 := rfl
    obtain ⟨e,r⟩ := ia (by omega)
    rw [roots_node]
    refine ⟨congrArg (Forest.node c) e,fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (kid_rel P H m h c (by omega)).K
    exact r x hx

/-- THE FORM FOR `label`. It takes the roots with the sites of the undepthed states and runs over their suffixes with
those sites or with fewer. `hN` is about the empty label at the depth in question. -/
theorem label_runs {mn : Use} (h : m.r = true) (hf : m.f = true → mn.f = true) (hd : m.d = true → mn.d = true)
    {k : Option ℕ} {nilT : Quad} (hN : QRel S m 1 nilT fun y ↦ (stateA k false .nil y τ).scale τ) (u : Forest)
    (lt : nodes u < S.n) (bs : List Pk) : forestOf (rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u) = u ∧
      Tails S m k (rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u)
        (runs E m nilT (rootsOf E ⟨true,mn.f,mn.d,mn.l⟩ u) bs) := by
  obtain ⟨e,r⟩ := roots_rel P H ⟨true,mn.f,mn.d,mn.l⟩ rfl u lt
  refine ⟨e,runs_rel P H m h hN _ (fun a ha ↦ (r a ha).mono (fun _ ↦ rfl) hf hd) ?_ bs⟩
  rw [e]
  exact lt
end Labels

end
end Domino.Motif.Eight.Arith.Pack
