module

public import Growth1324.Forest.Bundle.Recovery

@[expose] public section

/-! Each shuffle letter contributes one block. The run lengths are witnesses
in a proposition. Only the two rows and the shuffle are stored. -/

namespace Growth1324.Forest.Bundle
open Trace Letter

inductive Blocks : Letters → Prop where
  | nil : Blocks []
  | x (n : Nat) {w : Letters} : Blocks w → Blocks (a :: (List.replicate n b ++ w))
  | y (n : Nat) {w : Letters} : Blocks w → Blocks (List.replicate n c ++ d :: w)

def Expansion (z : Triple) (w : Letters) : Prop := Blocks w ∧ project w = z

variable {u v w : Letters} {z : Triple}

theorem Blocks.append (hu : Blocks u) (hv : Blocks v) : Blocks (u ++ v) := by
  induction hu with
  | nil => exact hv
  | x n _ ih => simpa only [List.cons_append, List.append_assoc] using Blocks.x n ih
  | y n _ ih => simpa only [List.cons_append, List.append_assoc] using Blocks.y n ih

theorem Blocks.no_b (h : Blocks w) : w[0]? ≠ some b := by
  cases h with
  | nil => simp
  | x => simp
  | y n => cases n <;> simp [List.replicate_succ]

theorem prepend_b (h : Bundled w) (n : Nat) : Bundled (List.replicate n b ++ w) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih.cons (by simp [Adj])

theorem prepend_c (h : Bundled (d :: w)) (n : Nat) : Bundled (List.replicate n c ++ d :: w) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    apply ih.cons
    cases n <;> simp [List.replicate_succ, Adj]

theorem Blocks.bundled (h : Blocks w) : Bundled w := by
  induction h with
  | nil => exact bundled_nil
  | x n _ ih => exact (prepend_b ih n).cons (by simp [Adj])
  | y n hw ih =>
    apply prepend_c
    apply ih.cons
    intro y hy
    refine ⟨?_, by simp⟩
    rintro rfl
    exact False.elim (hw.no_b hy)

theorem project_x (n : Nat) (w : Letters) :
    project (a :: (List.replicate n b ++ w)) =
      ⟨true :: (List.replicate n false ++ row left w), row right w, true :: row join w⟩ := by
  have runs : row left (List.replicate n b) = List.replicate n false ∧
      row right (List.replicate n b) = [] ∧ row join (List.replicate n b) = [] := by
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ]
      exact ⟨congrArg (List.cons false) ih.1, ih.2⟩
  unfold row at runs
  simp [project, row, List.filterMap_cons, left, right, join, runs.1, runs.2.1, runs.2.2]

theorem project_y (n : Nat) (w : Letters) :
    project (List.replicate n c ++ d :: w) =
      ⟨row left w, List.replicate n true ++ false :: row right w, false :: row join w⟩ := by
  have runs : row left (List.replicate n c) = [] ∧
      row right (List.replicate n c) = List.replicate n true ∧ row join (List.replicate n c) = [] := by
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ]
      exact ⟨ih.1, congrArg (List.cons true) ih.2.1, ih.2.2⟩
  unfold row at runs
  simp [project, row, List.filterMap_cons, left, right, join, runs.1, runs.2.1, runs.2.2]

theorem split_run (x : Bool) (l : Bits) :
    ∃ n t, l = List.replicate n x ++ t ∧ t[0]? ≠ some x := by
  induction l with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons y l ih =>
    by_cases e : y = x
    · subst y
      obtain ⟨n, t, rfl, ht⟩ := ih
      exact ⟨n+1, t, by rw [List.replicate_succ, List.cons_append], ht⟩
    · exact ⟨0, y :: l, rfl, by simpa using e⟩

def EndOK (r : Bits) : Prop := ∀ p : Bits, r ≠ p ++ [true]

theorem split_close {r : Bits} (h : 0 < r.count false) :
    ∃ n t, r = List.replicate n true ++ false :: t := by
  obtain ⟨n, t, rfl, ht⟩ := split_run true r
  cases t with
  | nil => simp at h
  | cons x t =>
    cases x with
    | false => exact ⟨_, _, rfl⟩
    | true => exact False.elim (ht rfl)

theorem expand_rows (s l r : Bits) (hl : l[0]? ≠ some false) (hr : EndOK r)
    (lc : l.count true = s.count true) (rc : r.count false = s.count false) :
    ∃ w, Expansion ⟨l, r, s⟩ w := by
  induction s generalizing l r with
  | nil =>
    have el : l = [] := by
      cases l with
      | nil => rfl
      | cons x l => cases x <;> simp_all
    have er : r = [] := by
      obtain ⟨n, t, rfl, ht⟩ := split_run true r
      cases t with
      | nil =>
        cases n with
        | zero => rfl
        | succ n =>
          apply False.elim (hr (List.replicate n true) _)
          rw [List.append_nil, List.replicate_succ']
      | cons x t => cases x <;> simp_all
    subst l r
    exact ⟨[], Blocks.nil, rfl⟩
  | cons x s ih =>
    cases x with
    | true =>
      obtain ⟨l', rfl⟩ : ∃ l', l = true :: l' := by
        cases l with
        | nil => simp at lc
        | cons y l => cases y <;> simp_all
      obtain ⟨n, t, rfl, ht⟩ := split_run false l'
      obtain ⟨w, hw, eq⟩ := ih t r ht hr (by simpa [List.count_replicate] using lc)
        (by simpa using rc)
      have rows : row left w = t ∧ row right w = r ∧ row join w = s := by
        simpa [project] using eq
      exact ⟨_, hw.x n, by rw [project_x, rows.1, rows.2.1, rows.2.2]⟩
    | false =>
      obtain ⟨n, t, rfl⟩ := split_close (r := r) (by simp [rc])
      have ht : EndOK t := by
        rintro p rfl
        apply hr (List.replicate n true ++ false :: p)
        rw [List.append_assoc, List.cons_append]
      obtain ⟨w, hw, eq⟩ := ih l t hl ht (by simpa using lc)
        (by simpa [List.count_replicate] using rc)
      have rows : row left w = l ∧ row right w = t ∧ row join w = s := by
        simpa [project] using eq
      exact ⟨_, hw.y n, by rw [project_y, rows.1, rows.2.1, rows.2.2]⟩

theorem Complete.expansion (h : Complete z) : ∃! w, Expansion z w := by
  have hl : z.first[0]? ≠ some false := by
    intro e
    obtain ⟨i, p⟩ := h.2.1.paired.2 _ e
    have := p.lt
    omega
  have hr : EndOK z.second := by
    intro t e
    have pos : z.second[t.length]? = some true := by
      rw [e, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    obtain ⟨j, p⟩ := h.2.2.paired.1 _ pos
    have lt := p.lt
    have bd := p.bound
    rw [e, List.length_append, List.length_singleton] at bd
    omega
  obtain ⟨w, hw⟩ := expand_rows z.shuffle z.first z.second hl hr h.1.1 h.1.2
  exact ⟨w, hw, fun _ hv => recover hv.1.bundled hw.1.bundled (hv.2.trans hw.2.symm)⟩

noncomputable def expand (z : Triple) (h : Complete z) : Letters :=
  Classical.choose h.expansion.exists

theorem expand_spec (h : Complete z) : Expansion z (expand z h) :=
  Classical.choose_spec h.expansion.exists

end Growth1324.Forest.Bundle
