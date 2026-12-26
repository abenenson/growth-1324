module

public import Growth1324.Lower.Analytic.Turn.Sources.SingletonSolve
public import Mathlib.Data.List.Forall2

/-! # Straight-line certificates for spatial derivatives -/
@[expose] public section
namespace Domino.Motif.Eight.JetExpr
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

/-- Reference zero is the most recently certified row. -/
inductive Term (α : Type) where
  | src (a : α)
  | prev (n : ℕ)
  | add (a b : Term α)
  | sub (a b : Term α)
  | mul (a b : Term α)

variable {α : Type} {p : ℕ} {x : Point}

def compute (env : α → J p) (q : List (J p)) : Term α → J p
  | .src a => env a
  | .prev i => q[i]?.getD one
  | .add a b => compute env q a + compute env q b
  | .sub a b => compute env q a - compute env q b
  | .mul a b => compute env q a * compute env q b

/-- Fixed independently of any table of proposed intervals. -/
noncomputable def denote (env : α → Pilot.Fn) (q : List Pilot.Fn) : Term α → Pilot.Fn
  | .src a => env a
  | .prev i => q[i]?.getD (fun _ ↦ 1)
  | .add a b => fun y ↦ denote env q a y + denote env q b y
  | .sub a b => fun y ↦ denote env q a y - denote env q b y
  | .mul a b => fun y ↦ denote env q a y * denote env q b y

/-- Validate every intermediate cell and reject references outside the available suffix. -/
def guarded (env : α → J p) (q : List (J p)) : Term α → Bool
  | .src a => valid (env a)
  | .prev i => decide (i < q.length) && valid (q[i]?.getD one)
  | .add a b => guarded env q a && guarded env q b && valid (compute env q (.add a b))
  | .sub a b => guarded env q a && guarded env q b && valid (compute env q (.sub a b))
  | .mul a b => guarded env q a && guarded env q b && valid (compute env q (.mul a b))

def step (env : α → J p) (q : List (J p)) (e : Term α) (v : J p) : Bool :=
  guarded env q e && decide (compute env q e = v)

/-- Newest row first. An absent or surplus certificate row fails. -/
def accepts (env : α → J p) : List (Term α) → List (J p) → Bool
  | [], [] => true
  | e :: es, v :: vs => accepts env es vs && step env vs e v
  | _, _ => false

noncomputable def meanings (env : α → Pilot.Fn) : List (Term α) → List Pilot.Fn
  | [] => []
  | e :: es => let fs := meanings env es; denote env fs e :: fs

variable {env : α → J p} {f : α → Pilot.Fn} {vs : List (J p)} {fs : List Pilot.Fn}

theorem termSound (leaves : ∀ i, Spatial.Tracks x (env i) (f i))
    (past : List.Forall₂ (Spatial.Tracks x) vs fs) (e : Term α)
    (h : guarded env vs e = true) : Spatial.Tracks x (compute env vs e) (denote f fs e) := by
  induction e with
  | src i => exact leaves i
  | prev i =>
    have hi : i < vs.length := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have hj : i < fs.length := past.length_eq ▸ hi
    simp only [compute, denote, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.getD_some]
    exact past.get hi hj
  | add a b ha hb =>
    obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    exact (ha l).add (hb r)
  | sub a b ha hb =>
    obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    exact (ha l).sub (hb r)
  | mul a b ha hb =>
    obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
    exact (ha l).mul (hb r)

theorem stepSound (leaves : ∀ i, Spatial.Tracks x (env i) (f i))
    (past : List.Forall₂ (Spatial.Tracks x) vs fs) {e : Term α} {v : J p}
    (h : step env vs e v = true) : Spatial.Tracks x v (denote f fs e) := by
  obtain ⟨guard, eq⟩ := Bool.and_eq_true_iff.mp h
  rw [← of_decide_eq_true eq]
  exact termSound leaves past e guard

theorem sound (leaves : ∀ i, Spatial.Tracks x (env i) (f i)) {es : List (Term α)}
    (ok : accepts env es vs = true) : List.Forall₂ (Spatial.Tracks x) vs (meanings f es) := by
  induction es generalizing vs with
  | nil =>
    cases vs with
    | nil => exact .nil
    | cons => contradiction
  | cons e es ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨tail, head⟩ := Bool.and_eq_true_iff.mp ok
      have h := ih tail
      exact .cons (stepSound leaves h head) h

end Domino.Motif.Eight.JetExpr
