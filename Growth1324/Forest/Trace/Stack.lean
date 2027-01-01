module

public import Growth1324.Forest.Trace.Matching

@[expose] public section

/-!
# The stack at a cut

The indices pending at cut k are ordered by position, with the largest on
top. At k = 0 there are none. A new open joins this set. A close consumes
exactly its top if present, and is unmatched otherwise. The residual list
retains original indices so that ranks still refer to the input word.
-/

namespace Growth1324.Forest.Trace

def Pending (w : Bits) (i k : Nat) : Prop :=
  w[i]? = some true ∧ i < k ∧ ∀ j < k, ¬ Pair w i j

def UnmatchedOpen (w : Bits) (i : Nat) : Prop :=
  w[i]? = some true ∧ ¬ ∃ j, Pair w i j

def UnmatchedClose (w : Bits) (j : Nat) : Prop :=
  w[j]? = some false ∧ ¬ ∃ i, Pair w i j

theorem pending_succ {w : Bits} {i k : Nat} :
    Pending w i (k+1) ↔ (i = k ∧ w[k]? = some true) ∨ (Pending w i k ∧ ¬ Pair w i k) := by
  constructor
  · rintro ⟨o, lt, h⟩
    by_cases e : i = k
    · exact Or.inl ⟨e, e ▸ o⟩
    · exact Or.inr ⟨⟨o, by omega, fun j hj => h j (by omega)⟩, h k (by omega)⟩
  · rintro (⟨rfl, o⟩ | ⟨⟨o, lt, h⟩, ne⟩)
    · refine ⟨o, by omega, ?_⟩
      intro j hj p
      have := p.lt
      omega
    · refine ⟨o, by omega, ?_⟩
      intro j hj
      by_cases e : j = k
      · exact e.symm ▸ ne
      · exact h j (by omega)

theorem Pending.above {w : Bits} {i k : Nat} (p : Pending w i k) (hk : k ≤ w.length) :
    ∀ t, i < t → t ≤ k → height w i < height w t := by
  obtain ⟨o, _, h⟩ := p
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro lt le
    cases t with
    | zero => omega
    | succ j =>
      by_cases e : i = j
      · subst j
        have := (height_step w (show i < w.length by omega)).resolve_right (by simp [o])
        omega
      have a := ih j (by omega) (by omega) (by omega)
      have b : height w (j+1) ≠ height w i := by
        intro eq
        apply h j (by omega)
        exact ⟨by omega, by omega, eq, fun t ht tj => ih t (by omega) ht (by omega)⟩
      rcases height_step w (show j < w.length by omega) with ⟨_, c⟩ | ⟨_, c⟩ <;> omega

/-- Search backwards from a down step to its last visit to the lower level. -/
theorem close_from {w : Bits} {i j : Nat} (c : w[j]? = some false) (ij : i < j)
    (low : height w i ≤ height w (j+1)) : ∃ k, i ≤ k ∧ Pair w k j := by
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp c
  have step := (height_step w hj).resolve_left (by simp [c])
  suffices aux : ∀ n, i+n < j →
      (∀ t, i+n < t → t ≤ j → height w (j+1) < height w t) →
      ∃ k, i ≤ k ∧ Pair w k j by
    apply aux (j-i-1) (by omega)
    intro t ht tj
    rw [show t = j by omega]
    omega
  intro n
  induction n with
  | zero =>
    intro _ a
    have b := a (i+1) (by omega) ij
    have eq : height w (j+1) = height w i := by
      rcases height_step w (lt_trans ij hj) with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
    exact ⟨i, le_rfl, ij, hj, eq, fun t ht tj => eq ▸ a t ht tj⟩
  | succ n ih =>
    intro lt a
    by_cases e : height w (j+1) = height w (i+n.succ)
    · refine ⟨i+n.succ, by omega, lt, hj, e, ?_⟩
      intro t ht tj
      rw [← e]
      exact a t ht tj
    apply ih (by omega)
    intro t ht tj
    by_cases et : t = i+n.succ
    · subst t
      have b := a (i+n.succ+1) (by omega) lt
      rcases height_step w (show i+n.succ < w.length by omega) with ⟨_, d⟩ | ⟨_, d⟩ <;>
        omega
    · exact a t (by omega) tj

theorem Pending.pop {w : Bits} {i j : Nat} (a : Pending w i j) (c : w[j]? = some false) :
    ∃ k, i ≤ k ∧ Pair w k j := by
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp c
  have := a.above hj.le j a.2.1 le_rfl
  have := (height_step w hj).resolve_left (by simp [c])
  exact close_from c a.2.1 (by omega)

theorem Pair.pending {w : Bits} {i j : Nat} (p : Pair w i j) : Pending w i j := by
  refine ⟨p.ends.1, p.lt, ?_⟩
  intro k hk q
  exact hk.ne (q.unique_close p)

theorem pair_iff_top {w : Bits} {i j : Nat} :
    Pair w i j ↔ w[j]? = some false ∧ Pending w i j ∧ ∀ k, Pending w k j → k ≤ i := by
  constructor
  · intro p
    refine ⟨p.ends.2.1, p.pending, ?_⟩
    intro k h
    obtain ⟨l, kl, q⟩ := h.pop p.ends.2.1
    exact q.unique_open p ▸ kl
  · rintro ⟨c, h, top⟩
    obtain ⟨k, ik, p⟩ := h.pop c
    exact (le_antisymm (top k p.pending) ik) ▸ p

theorem unmatched_close_iff {w : Bits} {j : Nat} :
    UnmatchedClose w j ↔ w[j]? = some false ∧ ¬ ∃ i, Pending w i j := by
  constructor
  · rintro ⟨c, h⟩
    refine ⟨c, ?_⟩
    rintro ⟨_, a⟩
    obtain ⟨k, _, p⟩ := a.pop c
    exact h ⟨k, p⟩
  · rintro ⟨c, h⟩
    exact ⟨c, fun ⟨i, p⟩ => h ⟨i, p.pending⟩⟩

theorem unmatched_open_iff {w : Bits} {i : Nat} :
    UnmatchedOpen w i ↔ Pending w i w.length := by
  constructor
  · rintro ⟨o, h⟩
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp o
    exact ⟨o, hi, fun j _ p => h ⟨j, p⟩⟩
  · rintro ⟨o, _, h⟩
    exact ⟨o, fun ⟨j, p⟩ => h j p.bound p⟩

theorem unmatched_order {w : Bits} {i j : Nat}
    (o : UnmatchedOpen w i) (c : UnmatchedClose w j) : j < i := by
  rcases lt_trichotomy i j with lt | e | gt
  · exact False.elim ((unmatched_close_iff.mp c).2
      ⟨i, o.1, lt, fun k _ p => o.2 ⟨k, p⟩⟩)
  · subst j
    have := c.1
    simp [o.1] at this
  · exact gt

/-- Retain only unmatched positions, in input order. -/
noncomputable def residual (w : Bits) : List Nat := by
  classical
  exact (List.range w.length).filter fun i => decide (UnmatchedClose w i ∨ UnmatchedOpen w i)

theorem residual_sorted (w : Bits) : (residual w).Pairwise (· < ·) := by
  exact List.Pairwise.filter _ List.pairwise_lt_range

theorem mem_residual {w : Bits} {i : Nat} :
    i ∈ residual w ↔ UnmatchedClose w i ∨ UnmatchedOpen w i := by
  simp only [residual, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rcases h with a | a <;> obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp a.1 <;> exact lt

theorem residual_order {w : Bits} {i j : Nat} (hi : i ∈ residual w) (hj : j ∈ residual w)
    (o : w[i]? = some true) (c : w[j]? = some false) : j < i := by
  apply unmatched_order (w := w)
  · exact (mem_residual.mp hi).resolve_left (fun a => by have := a.1; simp [o] at this)
  · exact (mem_residual.mp hj).resolve_right (fun a => by have := a.1; simp [c] at this)

theorem Balanced.paired {w : Bits} (b : Balanced w) :
    (∀ i, w[i]? = some true → ∃ j, Pair w i j) ∧
    (∀ j, w[j]? = some false → ∃ i, Pair w i j) := by
  obtain ⟨z, pos⟩ := (balanced_iff w).mp b
  constructor
  · intro i o
    by_contra h
    have a := unmatched_open_iff.mp (show UnmatchedOpen w i from ⟨o, h⟩)
    have := a.above le_rfl w.length a.2.1 le_rfl
    have := pos i a.2.1.le
    omega
  · intro j c
    obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp c
    have a := pos (j+1) hj
    have h0 : height w 0 = 0 := by simp [height, balance]
    have step := (height_step w hj).resolve_left (by simp [c])
    have lt : 0 < j := by
      by_contra h
      rw [show j = 0 by omega] at a step
      omega
    obtain ⟨i, _, p⟩ := close_from c lt (by omega)
    exact ⟨i, p⟩

end Growth1324.Forest.Trace
