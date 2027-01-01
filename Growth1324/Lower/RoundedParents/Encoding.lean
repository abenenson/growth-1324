module

public import Growth1324.Lower.RoundedParents.Intervals

@[expose] public section

namespace Growth1324.Lower.RoundedParents
open Growth1324.Forest.Trace TreeGaps BlockRenewal
open Growth1324.Forest.Cuts (rank)

def heads (u : List ℕ) : Bits := u.flatMap fun i => true :: List.replicate i false
def lasts (u : List ℕ) : Bits := (heads u.reverse).reverse

theorem heads_append (u v : List ℕ) : heads (u ++ v) = heads u ++ heads v := by
  simp [heads]

theorem lasts_append (u v : List ℕ) : lasts (u ++ v) = lasts u ++ lasts v := by
  simp [lasts, heads_append]

theorem heads_cons (n : ℕ) (u : List ℕ) :
    heads (n :: u) = true :: (List.replicate n false ++ heads u) := rfl

theorem heads_length (u : List ℕ) : (heads u).length = width u := by
  induction u with
  | nil => rfl
  | cons n u ih =>
    rw [heads_cons, List.length_cons, List.length_append, List.length_replicate, ih]
    change _ = n+1 + width u
    omega

theorem width_rev (u : List ℕ) : width u.reverse = width u := by
  simp [width, List.map_reverse]

theorem lasts_length (u : List ℕ) : (lasts u).length = width u := by
  rw [lasts, List.length_reverse, heads_length, width_rev]

theorem heads_count (u : List ℕ) : (heads u).count true = u.length := by
  induction u with
  | nil => rfl
  | cons n u ih => simp [heads_cons, List.count_replicate, ih]

theorem lasts_count (u : List ℕ) : (lasts u).count true = u.length := by
  simp [lasts, heads_count]

theorem heads_exists (b : Bits) : ∃ u, heads u = true :: b := by
  induction b with
  | nil => exact ⟨[0], rfl⟩
  | cons x b ih =>
    obtain ⟨u, e⟩ := ih
    cases x with
    | true => exact ⟨0 :: u, by rw [heads_cons, e]; rfl⟩
    | false =>
      cases u with
      | nil => contradiction
      | cons n u =>
        rw [heads_cons] at e
        exact ⟨(n+1) :: u, by rw [heads_cons, List.replicate_succ, List.cons_append,
          (List.cons.inj e).2]⟩

theorem lasts_exists (b : Bits) : ∃ u, lasts u = b ++ [true] := by
  obtain ⟨u, e⟩ := heads_exists b.reverse
  exact ⟨u.reverse, by simp [lasts, e]⟩

theorem first_gap {u v : List ℕ} {n m : ℕ} (e : heads (n :: u) = heads (m :: v)) :
    n ≤ m := by
  by_contra! lt
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show m ≤ n-1 by omega)
  rw [show n = m + (k+1) by omega, heads_cons, heads_cons, List.replicate_add,
    List.append_assoc, List.cons.injEq] at e
  have a := List.append_cancel_left e.2
  cases v <;> simp [heads, List.replicate_succ] at a

theorem heads_inj : Function.Injective heads := by
  intro u
  induction u with
  | nil =>
    intro v e
    have h := congrArg (List.count true) e
    simpa [heads_count] using h.symm
  | cons n u ih =>
    intro v e
    cases v with
    | nil => contradiction
    | cons m v =>
      obtain rfl := le_antisymm (first_gap e) (first_gap e.symm)
      rw [heads_cons, heads_cons] at e
      rw [ih (List.append_cancel_left (List.cons.inj e).2)]

theorem lasts_inj : Function.Injective lasts := fun _ _ e =>
  List.reverse_injective (heads_inj (List.reverse_injective e))

theorem heads_zero (n : ℕ) : heads (List.replicate n 0) = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, heads_cons, ih, List.replicate_succ]; rfl

theorem lasts_zero (n : ℕ) : lasts (List.replicate n 0) = List.replicate n true := by
  simp [lasts, heads_zero]

/-- Rank through any member of a run counts its head exactly once. -/
theorem through_run (u v : List ℕ) {k j : ℕ} (hj : j ≤ k) :
    rank (heads (u ++ k :: v)) true (width u + j + 1) = u.length + 1 := by
  rw [heads_append, heads_cons, ← heads_length u, Nat.add_assoc, rank,
    List.take_length_add_append, List.count_append, heads_count, List.take_succ_cons,
    List.take_append_of_le_length (by simpa using hj)]
  simp [List.take_replicate, List.count_replicate]

theorem next_run (u v : List ℕ) (h : width u < width (u ++ v)) :
    Occ (heads (u ++ v)) true u.length (width u) := by
  cases v with
  | nil => simp at h
  | cons n v =>
    rw [heads_append, heads_cons]
    exact ⟨_, _, rfl, heads_count u, heads_length u⟩

end Growth1324.Lower.RoundedParents
