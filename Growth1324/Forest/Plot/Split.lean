module

public import Growth1324.Forest.Plot.Cell

@[expose] public section

/-! A top slice and the transposed remainder, interleaved in position order. -/

namespace Growth1324.Forest.Plot
open Trace

def blend (m : ℕ) (w : Bits) (a b : Graph) : Graph := fun x y =>
  (∃ i, Occ w true i x ∧ a i y) ∨ (∃ i j, Occ w false i x ∧ b j i ∧ y = m+j)

structure Split (m n : ℕ) (w : Bits) (a b g : Graph) : Prop where
  top : Square m a
  rest : Square n b
  yes : w.count true = m
  no : w.count false = n
  graph : g = blend m w a b

variable {m n i j x y z : ℕ} {w v : Bits} {a b g c d : Graph}

theorem Split.len (s : Split m n w a b g) : w.length = m+n := by
  rw [← lengths, s.yes, s.no]

theorem Split.up (s : Split m n w a b g) (o : Occ w true i x) (p : a i y) : g x y := by
  rw [s.graph]
  exact Or.inl ⟨_, o, p⟩

theorem Split.down (s : Split m n w a b g) (o : Occ w false i x) (p : b j i) :
    g x (m+j) := by
  rw [s.graph]
  exact Or.inr ⟨_, _, o, p, rfl⟩

theorem Split.above (s : Split m n w a b g) (p : g x y) (l : y < m) :
    ∃ i, Occ w true i x ∧ a i y := by
  rw [s.graph] at p
  rcases p with h | ⟨_, _, _, _, rfl⟩
  · exact h
  · omega

theorem Split.below (s : Split m n w a b g) (p : g x y) (l : m ≤ y) :
    ∃ i j, Occ w false i x ∧ b j i ∧ y = m+j := by
  rw [s.graph] at p
  rcases p with ⟨_, _, h⟩ | h
  · exact (l.not_gt (s.top.bounds h).2).elim
  · exact h

theorem Split.square (s : Split m n w a b g) : Square (m+n) g := by
  constructor
  · intro x y p
    rw [s.graph] at p
    have := s.len
    rcases p with ⟨_, o, h⟩ | ⟨_, _, o, h, rfl⟩
    · have := (occBound o).2
      have := (s.top.bounds h).2
      omega
    · have := (occBound o).2
      have := (s.rest.bounds h).1
      omega
  · intro x hx
    obtain ⟨t, i, o⟩ := occAt (hx.trans_eq s.len.symm)
    cases t
    · obtain ⟨j, p⟩ := s.rest.col ((occBound o).1.trans_eq s.no)
      exact ⟨_, s.down o p⟩
    · obtain ⟨j, p⟩ := s.top.row ((occBound o).1.trans_eq s.yes)
      exact ⟨_, s.up o p⟩
  · intro y hy
    by_cases l : y < m
    · obtain ⟨i, p⟩ := s.top.col l
      obtain ⟨x, o⟩ := occ_exists ((s.top.bounds p).1.trans_eq s.yes.symm)
      exact ⟨_, s.up o p⟩
    · obtain ⟨i, p⟩ := s.rest.row (show y-m < n by omega)
      obtain ⟨x, o⟩ := occ_exists ((s.rest.bounds p).2.trans_eq s.no.symm)
      exact ⟨x, by simpa only [Nat.add_sub_of_le (le_of_not_gt l)] using s.down o p⟩
  · intro x y z p q
    rw [s.graph] at p q
    rcases p with ⟨i, o, e⟩ | ⟨i, j, o, e, rfl⟩ <;>
      rcases q with ⟨k, u, f⟩ | ⟨k, l, u, f, rfl⟩
    · obtain rfl := (occSame o u).2
      exact s.top.rowEq e f
    · cases (occSame o u).1
    · cases (occSame o u).1
    · obtain rfl := (occSame o u).2
      rw [s.rest.colEq e f]
  · intro x y z p q
    by_cases l : y < m
    · obtain ⟨_, o, e⟩ := s.above p l
      obtain ⟨_, u, f⟩ := s.above q l
      obtain rfl := s.top.colEq e f
      exact occ_unique o u
    · obtain ⟨_, _, o, e, rfl⟩ := s.below p (le_of_not_gt l)
      obtain ⟨_, _, u, f, eq⟩ := s.below q (le_of_not_gt l)
      obtain rfl := Nat.add_left_cancel eq
      obtain rfl := s.rest.rowEq e f
      exact occ_unique o u

theorem Split.mark (s : Split m n w a b g) (p : g x y) :
    w[x]? = some true ↔ y < m := by
  constructor
  · intro e
    by_contra! l
    obtain ⟨_, _, o, _, _⟩ := s.below p l
    cases e.symm.trans (occ_iff.mp o).1
  · intro l
    obtain ⟨_, o, _⟩ := s.above p l
    exact (occ_iff.mp o).1

theorem Split.unique (s : Split m n w a b g) (t : Split m n v c d g) :
    w = v ∧ a = c ∧ b = d := by
  have eq : w = v := by
    apply wordExt (s.len.trans t.len.symm)
    intro x
    by_cases l : x < m+n
    · obtain ⟨y, p⟩ := s.square.row l
      exact (s.mark p).trans (t.mark p).symm
    · simp [List.getElem?_eq_none (show w.length ≤ x by rw [s.len]; omega),
        List.getElem?_eq_none (show v.length ≤ x by rw [t.len]; omega)]
  subst v
  refine ⟨rfl, ?_, ?_⟩
  · funext i y
    apply propext
    constructor
    · intro p
      obtain ⟨x, o⟩ := occ_exists ((s.top.bounds p).1.trans_eq s.yes.symm)
      obtain ⟨_, u, f⟩ := t.above (s.up o p) (s.top.bounds p).2
      rwa [(occSame o u).2]
    · intro p
      obtain ⟨x, o⟩ := occ_exists ((t.top.bounds p).1.trans_eq t.yes.symm)
      obtain ⟨_, u, f⟩ := s.above (t.up o p) (t.top.bounds p).2
      rwa [(occSame o u).2]
  · funext j i
    apply propext
    constructor
    · intro p
      obtain ⟨x, o⟩ := occ_exists ((s.rest.bounds p).2.trans_eq s.no.symm)
      obtain ⟨_, _, u, f, e⟩ := t.below (s.down o p) (by omega)
      rwa [(occSame o u).2, Nat.add_left_cancel e]
    · intro p
      obtain ⟨x, o⟩ := occ_exists ((t.rest.bounds p).2.trans_eq t.no.symm)
      obtain ⟨_, _, u, f, e⟩ := s.below (t.down o p) (by omega)
      rwa [(occSame o u).2, Nat.add_left_cancel e]

theorem squareBand {l r : ℕ} {t : Bool} (s : Square n g) (len : w.length = n)
    (le : l+r ≤ n) (mark : ∀ x y, g x y → (w[x]? = some t ↔ l ≤ y ∧ y < l+r)) :
    w.count t = r ∧ Square r (fun i j => ∃ x, Occ w t i x ∧ g x (l+j)) := by
  let h : Graph := fun i j => ∃ x, Occ w t i x ∧ g x (l+j)
  have bound {i j} (p : h i j) : i < w.count t ∧ j < r := by
    obtain ⟨x, o, e⟩ := p
    have := (mark _ _ e).mp (occ_iff.mp o).1
    exact ⟨(occBound o).1, by omega⟩
  have row : ∀ i < w.count t, ∃ j < r, h i j := by
    intro i hi
    obtain ⟨x, o⟩ := occ_exists hi
    obtain ⟨y, p⟩ := s.row ((occBound o).2.trans_eq len)
    have := (mark _ _ p).mp (occ_iff.mp o).1
    exact ⟨y-l, by omega, x, o, by rwa [Nat.add_sub_of_le this.1]⟩
  have col : ∀ j < r, ∃ i < w.count t, h i j := by
    intro j hj
    obtain ⟨x, p⟩ := s.col (show l+j < n by omega)
    have o : Occ w t ((w.take x).count t) x :=
      occ_iff.mpr ⟨(mark _ _ p).mpr (by omega), rfl⟩
    exact ⟨_, (occBound o).1, x, o, p⟩
  have ri : ∀ {i j k}, h i j → h i k → j = k := by
    rintro _ _ _ ⟨_, o, e⟩ ⟨_, u, f⟩
    obtain rfl := occ_unique o u
    exact Nat.add_left_cancel (s.rowEq e f)
  have ci : ∀ {i k j}, h i j → h k j → i = k := by
    rintro _ _ _ ⟨_, o, e⟩ ⟨_, u, f⟩
    obtain rfl := s.colEq e f
    exact (occSame o u).2
  have eq := le_antisymm (capacity row ci) (capacity (g := fun j i => h i j) col ri)
  refine ⟨eq, fun {_ _} p => ⟨(bound p).1.trans_eq eq, (bound p).2⟩, ?_, ?_, ri, ci⟩
  · intro i hi
    obtain ⟨j, _, p⟩ := row i (hi.trans_eq eq.symm)
    exact ⟨j, p⟩
  · intro j hj
    obtain ⟨i, _, p⟩ := col j hj
    exact ⟨i, p⟩

theorem split_exists (s : Square (m+n) g) : ∃ w a b, Split m n w a b g := by
  classical
  let w := List.ofFn fun i : Fin (m+n) => decide (∃ y, g i y ∧ y < m)
  have len : w.length = m+n := List.length_ofFn
  have mark (x y : ℕ) (p : g x y) : w[x]? = some true ↔ y < m := by
    rw [List.getElem?_eq_getElem ((s.bounds p).1.trans_eq len.symm)]
    simp only [w, List.getElem_ofFn, Option.some.injEq, decide_eq_true_eq]
    constructor
    · rintro ⟨z, q, l⟩
      rwa [s.rowEq p q]
    · exact fun l => ⟨_, p, l⟩
  obtain ⟨ht, sa⟩ := squareBand (l := 0) (r := m) (t := true) s len (by omega)
    (fun x y p => by simpa using mark x y p)
  simp only [Nat.zero_add] at sa
  have neg (x y : ℕ) (p : g x y) : w[x]? = some false ↔ m ≤ y ∧ y < m+n := by
    have e := mark x y p
    have l := (s.bounds p).2
    have h := (s.bounds p).1.trans_eq len.symm
    rw [List.getElem?_eq_getElem h] at e ⊢
    cases d : w[x] <;> rw [d] at e <;> simp at e ⊢ <;> omega
  obtain ⟨hf, sb⟩ := squareBand s len le_rfl neg
  let a : Graph := fun i y => ∃ x, Occ w true i x ∧ g x y
  let b : Graph := fun j i => ∃ x, Occ w false i x ∧ g x (m+j)
  refine ⟨w, a, b, sa, ⟨fun p => (sb.bounds p).symm, sb.col, sb.row, sb.colEq, sb.rowEq⟩,
    ht, hf, ?_⟩
  funext x y
  apply propext
  constructor
  · intro p
    by_cases l : y < m
    · have o : Occ w true ((w.take x).count true) x := occ_iff.mpr ⟨(mark _ _ p).mpr l, rfl⟩
      exact Or.inl ⟨_, o, x, o, p⟩
    · have e := Nat.add_sub_of_le (le_of_not_gt l)
      have o : Occ w false ((w.take x).count false) x :=
        occ_iff.mpr ⟨(neg _ _ p).mpr ⟨le_of_not_gt l, (s.bounds p).2⟩, rfl⟩
      exact Or.inr ⟨_, y-m, o, ⟨x, o, by rwa [e]⟩, e.symm⟩
  · rintro (⟨_, o, _, u, p⟩ | ⟨_, _, o, ⟨_, u, p⟩, rfl⟩) <;> rwa [occ_unique o u]

end Growth1324.Forest.Plot
