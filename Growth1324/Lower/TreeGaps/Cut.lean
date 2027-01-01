module

public import Growth1324.Lower.TreeGaps.Join

@[expose] public section

/-! A free cut records simultaneous whole-tree boundaries, including both ends. -/
namespace Growth1324.Lower.TreeGaps
open Growth1324.Forest.Trace

def Boundary (F : Forest) (n : Nat) : Prop := ∃ A B : Forest, F = A ++ B ∧ n = size A

def Free (F G : Forest) (s : Bits) (j : Nat) : Prop :=
  j ≤ s.length ∧ Boundary F ((s.take j).count true) ∧ Boundary G ((s.take j).count false)

structure Pieces where
  x₁ : Forest
  x₂ : Forest
  y₁ : Forest
  y₂ : Forest
  front : Bits
  back : Bits

def Split (F G : Forest) (s : Bits) (j : Nat) (p : Pieces) : Prop :=
  F = p.x₁ ++ p.x₂ ∧ G = p.y₁ ++ p.y₂ ∧ s = p.front ++ p.back ∧ j = p.front.length ∧
  Join p.x₁ p.y₁ p.front ∧ Join p.x₂ p.y₂ p.back

variable {F G A B C D : Forest} {s u v : Bits} {n j : Nat} {p q : Pieces}

theorem size_zero (h : size F = 0) : F = [] := by
  cases F with
  | nil => rfl
  | cons a F =>
    rw [size_cons] at h
    have := (tree_counts a).2.2
    omega

theorem split_le (e : A ++ B = C ++ D) (h : size A ≤ size C) :
    ∃ U : Forest, C = A ++ U ∧ B = U ++ D := by
  induction A generalizing C with
  | nil => exact ⟨C, rfl, e⟩
  | cons a A ih =>
    cases C with
    | nil =>
      change size (a :: A) ≤ 0 at h
      rw [size_cons] at h
      have := (tree_counts a).2.2
      omega
    | cons c C =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, eq⟩ := e
      rw [size_cons, size_cons] at h
      obtain ⟨U, rfl, hu⟩ := ih eq (by omega)
      exact ⟨U, rfl, hu⟩

theorem split_eq (e : A ++ B = C ++ D) (h : size A = size C) : A = C ∧ B = D := by
  obtain ⟨U, rfl, rfl⟩ := split_le e h.le
  rw [size_append] at h
  rw [size_zero (show size U = 0 by omega)]
  simp

theorem boundary_zero (F : Forest) : Boundary F 0 := ⟨[], F, rfl, rfl⟩

theorem boundary_end (F : Forest) : Boundary F (size F) :=
  ⟨F, [], (List.append_nil _).symm, rfl⟩

theorem boundary_head (h : n ≤ size A) (B : Forest) :
    Boundary (A ++ B) n ↔ Boundary A n := by
  constructor
  · rintro ⟨C, D, e, rfl⟩
    obtain ⟨U, hu, _⟩ := split_le e.symm h
    exact ⟨C, U, hu, rfl⟩
  · rintro ⟨C, D, rfl, rfl⟩
    exact ⟨C, D ++ B, List.append_assoc _ _ _, rfl⟩

theorem boundary_tail (A B : Forest) (n : Nat) :
    Boundary (A ++ B) (size A + n) ↔ Boundary B n := by
  constructor
  · rintro ⟨C, D, e, eq⟩
    obtain ⟨U, rfl, hu⟩ := split_le e (by omega)
    rw [size_append] at eq
    exact ⟨U, D, hu, by omega⟩
  · rintro ⟨C, D, rfl, rfl⟩
    exact ⟨A ++ C, D, (List.append_assoc _ _ _).symm, (size_append _ _).symm⟩

theorem free_zero (F G : Forest) (s : Bits) : Free F G s 0 :=
  ⟨Nat.zero_le _, boundary_zero _, boundary_zero _⟩

theorem free_end (h : Join F G s) : Free F G s s.length := by
  rw [Free, List.take_length, h.1, h.2]
  exact ⟨le_rfl, boundary_end _, boundary_end _⟩

theorem free_head (h : Join A C u) (hj : j ≤ u.length) (B D : Forest) (v : Bits) :
    Free (A ++ B) (C ++ D) (u ++ v) j ↔ Free A C u j := by
  have le (x : Bool) : (u.take j).count x ≤ u.count x := by
    have e : (u.take j).count x + (u.drop j).count x = u.count x := by
      rw [← List.count_append, List.take_append_drop]
    omega
  have a := le true
  have c := le false
  rw [h.1] at a
  rw [h.2] at c
  rw [Free, Free, List.length_append, List.take_append_of_le_length hj,
    boundary_head a, boundary_head c]
  exact and_congr_left' (iff_of_true (by omega) hj)

theorem free_tail (h : Join A C u) (B D : Forest) (v : Bits) (j : Nat) :
    Free (A ++ B) (C ++ D) (u ++ v) (u.length + j) ↔ Free B D v j := by
  simp only [Free, List.length_append, Nat.add_le_add_iff_left, List.take_length_add_append,
    List.count_append, h.1, h.2, boundary_tail]

theorem Split.free (e : Split F G s j p) : Free F G s j := by
  obtain ⟨rfl, rfl, rfl, rfl, a, _⟩ := e
  exact (free_head a le_rfl _ _ _).mpr (free_end a)

theorem Split.legal (e : Split F G s j p) :
    Legal F G s ↔ Legal p.x₁ p.y₁ p.front ∧ Legal p.x₂ p.y₂ p.back := by
  obtain ⟨rfl, rfl, rfl, _, a, b⟩ := e
  exact legal_append_iff a b

theorem Split.unique (e : Split F G s j p) (d : Split F G s j q) : p = q := by
  cases p with
  | mk A B C D u v =>
    cases q with
    | mk E H I J w z =>
      simp only [Split] at e d
      obtain ⟨rfl, rfl, rfl, rfl, hu, _⟩ := e
      obtain ⟨x, y, t, len, hw, _⟩ := d
      have eq := congrArg (List.take u.length) t
      rw [List.take_left, len, List.take_left] at eq
      subst w
      obtain rfl := List.append_cancel_left t
      obtain ⟨rfl, rfl⟩ := split_eq x (hu.1.symm.trans hw.1)
      obtain ⟨rfl, rfl⟩ := split_eq y (hu.2.symm.trans hw.2)
      rfl

theorem free_iff_split (h : Join F G s) : Free F G s j ↔ ∃! p, Split F G s j p := by
  constructor
  · rintro ⟨le, ⟨A, B, rfl, a⟩, C, D, rfl, c⟩
    have t := h.1
    have f := h.2
    rw [← List.take_append_drop j s, List.count_append, a, size_append] at t
    rw [← List.take_append_drop j s, List.count_append, c, size_append] at f
    have e : Split (A ++ B) (C ++ D) s j ⟨A, B, C, D, s.take j, s.drop j⟩ :=
      ⟨rfl, rfl, (List.take_append_drop j s).symm, by simp [Nat.min_eq_left le],
        ⟨a, c⟩, Nat.add_left_cancel t, Nat.add_left_cancel f⟩
    exact ⟨_, e, fun _ d => Split.unique d e⟩
  · rintro ⟨p, e, _⟩
    exact e.free

end Growth1324.Lower.TreeGaps
