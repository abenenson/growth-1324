module

public import Growth1324.Lower.DecoratedStacks.Painting

@[expose] public section

/-! Factor at the first positive simultaneous boundary and repeat. -/
namespace Growth1324.Lower.DecoratedStacks
open Growth1324.Forest.Trace TreeGaps
noncomputable section

def Runs : ℕ → Type
  | 0 => Unit
  | n+1 => ℕ × Runs n

def entries : (n : ℕ) → Runs n → List ℕ
  | 0, _ => []
  | n+1, q => q.1 :: entries n q.2

structure Painter (F G : Forest) (s : Bits) (n : ℕ) where
  even : Runs n → Bits
  odd : Runs n → Bits
  tags : Runs n → Tags
  draws : ∀ q, Drawing F G s (entries n q) (even q) (odd q) (tags q)
  inj : Function.Injective tags

variable {F G A C : Forest} {s u v : Bits} {n m : ℕ}

theorem first_piece (h : Legal F G s) (ne : s ≠ []) :
    ∃ p : Pieces, Split F G s p.front.length p ∧ k p.x₁ p.y₁ p.front = 1 := by
  classical
  have join := join_iff.mpr h.1
  have ex : ∃ j, 0 < j ∧ Free F G s j :=
    ⟨s.length, List.length_pos_iff.mpr ne, free_end join⟩
  obtain ⟨pos, free⟩ := Nat.find_spec ex
  obtain ⟨p, sp, _⟩ := (free_iff_split join).mp free
  have len := sp.2.2.2.1
  refine ⟨p, len ▸ sp, ?_⟩
  have hj := sp.2.2.2.2.1
  have back (j : ℕ) (le : j ≤ p.front.length) (a : Free p.x₁ p.y₁ p.front j) :
      Free F G s j := by
    rw [sp.1, sp.2.1, sp.2.2.1]
    exact (free_head hj le _ _ _).mpr a
  obtain ⟨m, em⟩ := Nat.exists_eq_succ_of_ne_zero (show p.front.length ≠ 0 by omega)
  unfold k tally
  rw [em, Finset.sum_range_succ]
  have z : (∑ i ∈ Finset.range m, tick (Free p.x₁ p.y₁ p.front (i+1))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have := Finset.mem_range.mp hi
    have no : ¬ Free p.x₁ p.y₁ p.front (i+1) :=
      fun e => Nat.find_min ex (m := i+1) (by omega) ⟨by omega, back _ (by omega) e⟩
    simp [tick, no]
  rw [Nat.succ_eq_add_one] at em
  rw [z, ← em]
  simp [tick, free_end hj]

theorem run_unique {a b : Tags} (ha : a.head? ≠ some none) (hb : b.head? ≠ some none)
    (e : List.replicate n none ++ a = List.replicate m none ++ b) : n = m ∧ a = b := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl, e⟩
    | succ m => exact (ha (congrArg List.head? e)).elim
  | succ n ih =>
    cases m with
    | zero => exact (hb (congrArg List.head? e.symm)).elim
    | succ m =>
      obtain ⟨rfl, eq⟩ := ih (m := m) (List.cons.inj e).2
      exact ⟨rfl, eq⟩

def Painter.prepend (h : Legal A C u) (one : k A C u = 1) (p : Painter F G v n) :
    Painter (A ++ F) (C ++ G) (u ++ v) (n+1) where
  even q := row A ++ (dots q.1 ++ p.even q.2)
  odd q := u ++ (dots q.1 ++ p.odd q.2)
  tags q := u.map some ++ (List.replicate q.1 none ++ p.tags q.2)
  draws q := Drawing.step h one q.1 (p.draws q.2)
  inj := by
    intro q r eq
    obtain ⟨a, b⟩ := run_unique (n := q.1) (m := r.1)
      (p.draws q.2).sound.start (p.draws r.2).sound.start (List.append_cancel_left eq)
    exact Prod.ext a (p.inj b)

theorem painter_exists (h : Legal F G s) (count : k F G s = n) :
    Nonempty (Painter F G s n) := by
  induction n generalizing F G s with
  | zero =>
    have es : s = [] := by
      by_contra ne
      obtain ⟨p, sp, one⟩ := first_piece h ne
      rw [sp.k_add, one] at count
      omega
    subst s
    have j := join_iff.mpr h.1
    have ef := size_zero (show size F = 0 from j.1.symm)
    have eg := size_zero (show size G = 0 from j.2.symm)
    subst F G
    exact ⟨⟨fun _ => [], fun _ => [], fun _ => [], fun _ => .nil,
      fun a b _ => @Subsingleton.elim Unit _ a b⟩⟩
  | succ n ih =>
    have ne : s ≠ [] := by
      rintro rfl
      simp [k, tally] at count
    obtain ⟨p, sp, one⟩ := first_piece h ne
    obtain ⟨a, b⟩ := sp.legal.mp h
    rw [sp.k_add, one] at count
    obtain ⟨tail⟩ := ih b (by omega)
    rw [sp.1, sp.2.1, sp.2.2.1]
    exact ⟨tail.prepend a one⟩

abbrev Shuffle (F G : Forest) := {s : Bits // Legal F G s}

def paint (s : Shuffle F G) : Painter F G s.val (k F G s.val) :=
  Classical.choice (painter_exists s.property rfl)

theorem paint_injective (s : Shuffle F G) {q r : Runs (k F G s.val)}
    (hx : (paint s).even q = (paint s).even r)
    (hw : (paint s).odd q = (paint s).odd r) : q = r := by
  have d := (paint s).draws q
  rw [hx, hw] at d
  exact (paint s).inj (recover d ((paint s).draws r)).2.2

end
end Growth1324.Lower.DecoratedStacks
