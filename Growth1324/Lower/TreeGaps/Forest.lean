module

public import Growth1324.Forest.ReflectedEdge.Append
public import Mathlib.Data.Nat.Find

@[expose] public section

/-! Primitive contours and the positions of matched pairs in their concatenation. -/
namespace Growth1324.Lower.TreeGaps
open Growth1324.Forest.Trace Growth1324.Forest.ReflectedEdge

def Primitive (u : Bits) : Prop :=
  Balanced u ∧ 0 < u.length ∧ ∀ n, 0 < n → n < u.length → ¬ Balanced (u.take n)

abbrev Tree := {u : Bits // Primitive u}
abbrev Forest := List Tree
def half (a : Tree) := a.val.length / 2
def size (F : Forest) := (F.map half).sum
def row (F : Forest) : Bits := (F.map Subtype.val).flatten

variable {u v : Bits} {F G : Forest} {i j k l : Nat}

theorem tree_counts (a : Tree) :
    a.val.count true = half a ∧ a.val.count false = half a ∧ 0 < half a := by
  have := Growth1324.Forest.Cuts.binary_length a.val
  have := a.property.1.1
  have := a.property.2.1
  unfold half
  omega

theorem size_cons (a : Tree) (F : Forest) : size (a :: F) = half a + size F := by
  simp [size]

theorem size_append (F G : Forest) : size (F ++ G) = size F + size G := by
  simp [size]

theorem row_cons (a : Tree) (F : Forest) : row (a :: F) = a.val ++ row F := rfl

theorem row_append (F G : Forest) : row (F ++ G) = row F ++ row G := by
  simp [row]

theorem balanced_append (hu : Balanced u) : Balanced (u ++ v) ↔ Balanced v := by
  constructor
  · intro h
    refine ⟨?_, fun n hn => ?_⟩
    · have := h.1
      simp only [List.count_append, hu.1] at this
      omega
    · have := h.2 (u.length + n) (by simp [hn])
      rw [List.take_length_add_append, List.count_append, List.count_append, hu.1] at this
      omega
  · intro hv
    refine ⟨by simp [hu.1, hv.1], fun n hn => ?_⟩
    by_cases e : n ≤ u.length
    · rw [List.take_append_of_le_length e]
      exact hu.2 _ e
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge e)
    rw [List.length_append] at hn
    rw [List.take_length_add_append, List.count_append, List.count_append, hu.1]
    exact Nat.add_le_add_left (hv.2 m (by omega)) _

theorem row_balanced (F : Forest) : Balanced (row F) := by
  induction F with
  | nil => simp [row, Balanced]
  | cons a F ih => exact (balanced_append a.property.1).mpr ih

theorem row_count (F : Forest) (x : Bool) : (row F).count x = size F := by
  induction F with
  | nil => rfl
  | cons a F ih =>
    rw [row_cons, List.count_append, ih, size_cons]
    cases x
    · rw [(tree_counts a).2.1]
    · rw [(tree_counts a).1]

theorem first_le {a b : Tree} (h : a.val ++ u = b.val ++ v) :
    a.val.length ≤ b.val.length := by
  by_contra! lt
  apply a.property.2.2 _ b.property.2.1 lt
  rw [← List.take_append_of_le_length (l₂ := u) lt.le, h, List.take_left]
  exact b.property.1

theorem row_injective : Function.Injective row := by
  intro F
  induction F with
  | nil =>
    rintro (_ | ⟨b, G⟩) h
    · rfl
    · have := congrArg List.length h
      rw [row_cons, List.length_append, show row [] = [] from rfl, List.length_nil] at this
      have := b.property.2.1
      omega
  | cons a F ih =>
    rintro (_ | ⟨b, G⟩) h
    · have := congrArg List.length h
      rw [row_cons, List.length_append, show row [] = [] from rfl, List.length_nil] at this
      have := a.property.2.1
      omega
    rw [row_cons, row_cons] at h
    have eq := le_antisymm (first_le h) (first_le h.symm)
    have e := congrArg (List.take a.val.length) h
    rw [List.take_left, eq, List.take_left] at e
    have ab : a = b := Subtype.ext e
    subst b
    rw [ih (List.append_cancel_left h)]

theorem parse {w : Bits} (hw : Balanced w) : ∃! F : Forest, row F = w := by
  classical
  suffices ∃ F : Forest, row F = w by
    obtain ⟨F, h⟩ := this
    exact ⟨F, h, fun _ e => row_injective (e.trans h.symm)⟩
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    by_cases e : w = []
    · exact ⟨[], e.symm⟩
    have pos := List.length_pos_of_ne_nil e
    have ex : ∃ n, 0 < n ∧ n ≤ w.length ∧ Balanced (w.take n) :=
      ⟨_, pos, le_rfl, by rwa [List.take_length]⟩
    let n := Nat.find ex
    obtain ⟨hn, le, bal⟩ : 0 < n ∧ n ≤ w.length ∧ Balanced (w.take n) := Nat.find_spec ex
    have len : (w.take n).length = n := by simp [Nat.min_eq_left le]
    have prim : Primitive (w.take n) := by
      refine ⟨bal, len.symm ▸ hn, fun m hm ml h => ?_⟩
      rw [len] at ml
      rw [List.take_take, Nat.min_eq_left ml.le] at h
      exact Nat.find_min ex ml ⟨hm, ml.le.trans le, h⟩
    have hd : Balanced (w.drop n) := (balanced_append bal).mp (by rwa [List.take_append_drop])
    obtain ⟨F, hF⟩ := ih (w.drop n) (show (w.drop n).length < w.length by
      rw [List.length_drop]; omega) hd
    exact ⟨⟨_, prim⟩ :: F, by rw [row_cons, hF]; exact List.take_append_drop n w⟩

theorem pair_local (p : Pair (row F) i j) :
    ∃ A a B x y, F = A ++ a :: B ∧ i = (row A).length + x ∧
      j = (row A).length + y ∧ Pair a.val x y := by
  induction F generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero _ p.bound)
  | cons a F ih =>
    rw [row_cons] at p
    by_cases h : i < a.val.length
    · have op := p.ends.1
      rw [List.getElem?_append_left h] at op
      obtain ⟨q, pq⟩ := a.property.1.paired.1 _ op
      have eq := p.unique_close ((pair_head pq.bound).mpr pq)
      subst j
      exact ⟨[], a, F, i, q, rfl, (Nat.zero_add _).symm, (Nat.zero_add _).symm, pq⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ r).trans p.lt.le)
    obtain ⟨A, b, B, x, y, rfl, rfl, rfl, q⟩ := ih (pair_tail.mp p)
    exact ⟨a :: A, b, B, x, y, rfl, by rw [row_cons, List.length_append, Nat.add_assoc],
      by rw [row_cons, List.length_append, Nat.add_assoc], q⟩

theorem pair_at (A : Forest) (a : Tree) (B : Forest) (hj : j < a.val.length) :
    Pair (row (A ++ a :: B)) ((row A).length+i) ((row A).length+j) ↔ Pair a.val i j := by
  rw [row_append, row_cons, ← List.append_assoc]
  exact pair_factor_iff _ _ _ hj

theorem nested_local (p : Nested (row F) i j k l) :
    ∃ A a B x y r s, F = A ++ a :: B ∧ i = (row A).length + x ∧
      j = (row A).length + y ∧ k = (row A).length + r ∧ l = (row A).length + s ∧
      Nested a.val x y r s := by
  obtain ⟨outer, inner, ik, lj⟩ := p
  obtain ⟨A, a, B, x, y, rfl, rfl, rfl, q⟩ := pair_local outer
  have := inner.lt
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show (row A).length ≤ k by omega)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show (row A).length ≤ l by omega)
  have := q.bound
  exact ⟨A, a, B, x, y, r, s, rfl, rfl, rfl, rfl, rfl, q,
    (pair_at A a B (by omega : s < a.val.length)).mp inner, by omega, by omega⟩

end Growth1324.Lower.TreeGaps
