module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Lex

@[expose] public section

/-!
# Finite path traces

Cells, word positions and ranks start at zero. The alphabet consists of naturals
strictly below twice the width. Letter 2i closes in cell i, letter 2i+1 opens.
Thus edge 2i is a cell, edge 2i+1 its join with the next cell. Even on joins
true means open and false means close. We use the natural value of a Fin edge
index explicitly. Empty lists are allowed on every edge.
-/

namespace Growth1324.Forest.Trace

abbrev Word := List Nat
abbrev Bits := List Bool
abbrev Tracks (h : Nat) := Fin (2 * h - 1) → Bits

def Bounded (n : Nat) (w : Word) : Prop := ∀ x ∈ w, x < n

def sign (i : Nat) : Bool := decide (i % 2 = 1)

theorem sign_next (i : Nat) : sign (i+1) = !sign i := by
  unfold sign
  by_cases e : i % 2 = 1
  · simp [e, show (i+1) % 2 ≠ 1 by omega]
  · simp [e, show (i+1) % 2 = 1 by omega]

def Touch (i x : Nat) : Prop := x = i ∨ x = i+1

instance (i x : Nat) : Decidable (Touch i x) := by unfold Touch; infer_instance

def edge (i : Nat) : Word → Bits
  | [] => []
  | x :: w => if Touch i x then sign x :: edge i w else edge i w

def project (h : Nat) (w : Word) : Tracks h := fun i => edge i.val w

theorem cell_signs (i : Nat) : sign (2*i) = false ∧ sign (2*i+1) = true := by
  rw [sign_next]
  simp [sign]

theorem edge_append (i : Nat) (u v : Word) :
    edge i (u ++ v) = edge i u ++ edge i v := by
  induction u with
  | nil => rfl
  | cons x u ih => by_cases e : Touch i x <;> simp [edge, e, ih]

theorem project_append (h : Nat) (u v : Word) :
    project h (u ++ v) = fun i => project h u i ++ project h v i := by
  funext i
  exact edge_append _ _ _

theorem project_factor (h : Nat) (i : Fin (2*h-1)) {v w : Word}
    (f : ∃ l r, w = l ++ v ++ r) :
    ∃ a b, project h w i = a ++ project h v i ++ b := by
  obtain ⟨l, r, rfl⟩ := f
  exact ⟨project h l i, project h r i, by simp only [project, edge_append]⟩

theorem touch_inj {i x y : Nat} (a : Touch i x) (b : Touch i y) (e : sign x = sign y) :
    x = y := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simp_all [sign_next]

theorem count_edge {i x : Nat} (a : Touch i x) (w : Word) :
    (edge i w).count (sign x) = w.count x := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    by_cases e : y = x
    · subst y
      simp [edge, a, ih]
    · by_cases b : Touch i y
      · have ne : sign y ≠ sign x := fun eq => e (touch_inj b a eq)
        simp [edge, b, ih, ne, e]
      · simp [edge, b, ih, e]

/-- A position j with exactly k earlier occurrences of x. -/
def Occ {α : Type} [BEq α] (w : List α) (x : α) (k j : Nat) : Prop :=
  ∃ l r, w = l ++ x :: r ∧ l.count x = k ∧ l.length = j

theorem occ_unique {α : Type} [DecidableEq α] {w : List α} {x : α} {k j j' : Nat}
    (a : Occ w x k j) (b : Occ w x k j') : j = j' := by
  obtain ⟨l, r, rfl, rfl, rfl⟩ := a
  obtain ⟨s, t, eq, ec, rfl⟩ := b
  induction l generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons y s =>
      have e : x = y := (List.cons.inj eq).1
      subst y
      simp at ec
  | cons y l ih =>
    cases s with
    | nil =>
      have e : y = x := (List.cons.inj eq).1
      subst y
      simp at ec
    | cons z s =>
      obtain ⟨rfl, ht⟩ := List.cons.inj eq
      simp only [List.count_cons, Nat.add_right_cancel_iff] at ec
      exact congrArg Nat.succ (ih s ht ec)

theorem occ_exists {α : Type} [DecidableEq α] {w : List α} {x : α} {k : Nat}
    (hk : k < w.count x) : ∃ j, Occ w x k j := by
  induction w generalizing k with
  | nil => simp at hk
  | cons y w ih =>
    by_cases e : y = x
    · subst y
      cases k with
      | zero => exact ⟨0, [], w, rfl, rfl, rfl⟩
      | succ k =>
        obtain ⟨_, l, r, rfl, rfl, rfl⟩ := ih (k := k) (by simpa using hk)
        exact ⟨_, x :: l, r, rfl, by simp, rfl⟩
    · obtain ⟨_, l, r, rfl, rfl, rfl⟩ := ih (k := k) (by simpa [e] using hk)
      exact ⟨_, y :: l, r, rfl, by simp [e], rfl⟩

theorem occ_align {i x : Nat} (a : Touch i x) (l r : Word) :
    Occ (edge i (l ++ x :: r)) (sign x) (l.count x) (edge i l).length := by
  exact ⟨edge i l, edge i r, by simp [edge_append, edge, a], count_edge a l, rfl⟩

theorem shared_rank {i j x k : Nat} (a : Touch i x) (b : Touch j x) (w : Word)
    (hk : k < w.count x) :
    ∃ l r, w = l ++ x :: r ∧ l.count x = k ∧
      Occ (edge i w) (sign x) k (edge i l).length ∧
      Occ (edge j w) (sign x) k (edge j l).length := by
  obtain ⟨_, l, r, rfl, rfl, _⟩ := occ_exists hk
  exact ⟨l, r, rfl, rfl, occ_align a l r, occ_align b l r⟩

def Agree {h : Nat} (t : Tracks h) : Prop :=
  ∀ i j : Fin (2*h-1), i.val + 1 = j.val → (t i).count (sign j.val) = (t j).count (sign j.val)

theorem agree_project (h : Nat) (w : Word) : Agree (project h w) := by
  intro i j e
  exact (count_edge (Or.inr e.symm : Touch i.val j.val) w).trans
    (count_edge (Or.inl rfl : Touch j.val j.val) w).symm

end Growth1324.Forest.Trace
