module

public import Growth1324.Lower.TreeGaps.Cut

@[expose] public section

/-! Count cuts after steps. A boundary at zero never contributes to a count. -/
namespace Growth1324.Lower.TreeGaps
open Growth1324.Forest.Trace Finset
noncomputable section

open scoped Classical in
def tick (P : Prop) : Nat := if P then 1 else 0

def tally (P : Nat → Prop) (n : Nat) : Nat :=
  ∑ i ∈ range n, tick (P (i+1))

def k (F G : Forest) (s : Bits) := tally (Free F G s) s.length

/-- At step i the moving side reaches a whole-tree boundary. The other side
has the same count before and after this step and is strictly inside a tree. -/
def GapStep (F G : Forest) (s : Bits) (i : Nat) : Prop :=
  (s[i]? = some true ∧ Boundary F ((s.take (i+1)).count true) ∧
    ¬ Boundary G ((s.take (i+1)).count false)) ∨
  (s[i]? = some false ∧ Boundary G ((s.take (i+1)).count false) ∧
    ¬ Boundary F ((s.take (i+1)).count true))

def gaps (F G : Forest) (s : Bits) := ∑ i ∈ range s.length, tick (GapStep F G s i)

variable {F G A B C D : Forest} {s u v : Bits} {n j : Nat} {p : Pieces}

theorem tally_split {P Q R : Nat → Prop} {m : Nat}
    (front : ∀ i ≤ n, P i ↔ Q i) (back : ∀ i, P (n+i) ↔ R i) :
    tally P (n+m) = tally Q n + tally R m := by
  unfold tally
  rw [sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [front _ (mem_range.mp hi)]
  · apply sum_congr rfl
    intro i _
    rw [Nat.add_assoc, back]

theorem k_append (h : Join A C u) (B D : Forest) (v : Bits) :
    k (A ++ B) (C ++ D) (u ++ v) = k A C u + k B D v := by
  unfold k
  rw [List.length_append]
  exact tally_split (fun _ hj => free_head h hj B D v) (free_tail h B D v)

theorem Split.k_add (e : Split F G s j p) :
    k F G s = k p.x₁ p.y₁ p.front + k p.x₂ p.y₂ p.back := by
  obtain ⟨rfl, rfl, rfl, _, a, _⟩ := e
  exact k_append a _ _ _

theorem boundary_cons (a : Tree) (F : Forest) (hn : 0 < n) :
    Boundary (a :: F) n ↔ ∃ m, n = half a + m ∧ Boundary F m := by
  constructor
  · rintro ⟨(_ | ⟨b, A⟩), B, e, eq⟩
    · exact False.elim (hn.ne eq.symm)
    · simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨size A, eq.trans (size_cons _ _), A, B, rfl, rfl⟩
  · rintro ⟨_, rfl, A, B, rfl, rfl⟩
    exact ⟨a :: A, B, rfl, (size_cons _ _).symm⟩

theorem inside_iff (h : n ≤ size F) : ¬ Boundary F n ↔
    ∃ A a B, F = A ++ a :: B ∧ size A < n ∧ n < size A + half a := by
  constructor
  · intro hn
    have pos : 0 < n := Nat.pos_of_ne_zero fun e => hn (e.symm ▸ boundary_zero F)
    induction F generalizing n with
    | nil => exact False.elim (pos.not_ge h)
    | cons a F ih =>
      rw [size_cons] at h
      by_cases lt : n < half a
      · exact ⟨[], a, F, rfl, pos, by simpa [size] using lt⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
      have ne : ¬ Boundary F m := fun b => hn ((boundary_cons a F pos).mpr ⟨m, rfl, b⟩)
      have mp : 0 < m := Nat.pos_of_ne_zero fun e => ne (e.symm ▸ boundary_zero F)
      obtain ⟨A, b, B, rfl, lo, hi⟩ := ih (by omega) ne mp
      exact ⟨a :: A, b, B, rfl, by rw [size_cons]; omega, by rw [size_cons]; omega⟩
  · rintro ⟨A, a, B, rfl, lo, hi⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le lo.le
    rw [boundary_tail, boundary_cons _ _ (by omega)]
    rintro ⟨_, e, _⟩
    omega

theorem tally_single (a : Tree) : tally (Boundary [a]) (size [a]) = 1 := by
  have pos : 0 < size [a] := by simpa [size] using (tree_counts a).2.2
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  unfold tally
  rw [hm, sum_range_succ]
  have z : (∑ i ∈ range m, tick (Boundary [a] (i+1))) = 0 := by
    apply sum_eq_zero
    intro i hi
    have lt := mem_range.mp hi
    have ne : ¬ Boundary [a] (i+1) := by
      rw [boundary_cons _ _ (by omega)]
      rintro ⟨_, e, _⟩
      simp [size] at hm
      omega
    simp [tick, ne]
  rw [Nat.succ_eq_add_one] at hm
  rw [z, ← hm]
  simp [tick, boundary_end]

theorem tally_trees (F : Forest) : tally (Boundary F) (size F) = F.length := by
  induction F with
  | nil => simp [size, tally]
  | cons a F ih =>
    change tally (Boundary ([a] ++ F)) (size ([a] ++ F)) = F.length + 1
    rw [size_append, tally_split (fun _ h => boundary_head h F) (boundary_tail [a] F),
      tally_single, ih, Nat.add_comm]

theorem tick_partition (P Q : Prop) : tick (P ∧ Q) + tick (P ∧ ¬ Q) = tick P := by
  by_cases p : P <;> by_cases q : Q <;> simp [tick, p, q]

theorem count_prefix (F G : Forest) (s : Bits) (h : n ≤ s.length) :
    tally (Free F G s) n + (∑ i ∈ range n, tick (GapStep F G s i)) =
    tally (Boundary F) ((s.take n).count true) + tally (Boundary G) ((s.take n).count false) := by
  induction n with
  | zero => simp [tally]
  | succ i ih =>
    have prev := ih (by omega)
    unfold tally at prev ⊢
    rw [sum_range_succ, sum_range_succ (fun j => tick (GapStep F G s j))]
    have step := List.take_concat_get' s i h
    rw [Free, and_iff_right h, GapStep, List.getElem?_eq_getElem h, ← step]
    cases s[i] with
    | true =>
      simp
      rw [sum_range_succ (fun j => tick (Boundary F (j+1)))]
      have := tick_partition (Boundary F ((s.take i).count true + 1))
        (Boundary G ((s.take i).count false))
      omega
    | false =>
      simp
      rw [sum_range_succ (fun j => tick (Boundary G (j+1)))]
      have t := tick_partition (Boundary G ((s.take i).count false + 1))
        (Boundary F ((s.take i).count true))
      rw [and_comm] at t
      omega

theorem k_add_gaps (h : Join F G s) : k F G s + gaps F G s = F.length + G.length := by
  have t := count_prefix F G s (le_refl s.length)
  rw [List.take_length, h.1, h.2, tally_trees, tally_trees] at t
  exact t

end
end Growth1324.Lower.TreeGaps
