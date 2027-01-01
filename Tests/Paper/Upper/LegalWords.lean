module

public import Growth1324.Upper.Entropy
public import Growth1324.Upper.Survival.Words

@[expose] public section

/-! # Legal words as the paper defines them

The definition of legal words, and formula `eq:nopending`.

The library calls a word legal if no part of it is `Forbidden`. The paper has two rules, (L1) and (L2), and speaks of
partners. `legal_iff` shows that both mean the same. `legal_iff_fits` leads to the automaton of the library. -/

noncomputable section
open Growth1324.Upper
open scoped Classical

namespace PaperUpper

/-! ## A least value -/

/-- The least value of a function on a finite type. It is irreducible, so that Lean does not unfold it for the 512
states. -/
@[irreducible] def least {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty f

theorem least_pos {ι : Type} [Fintype ι] [Nonempty ι] {f : ι → ℝ} (h : ∀ i, 0 < f i) : 0 < least f := by
  rw [least, Finset.lt_inf'_iff]
  exact fun i _ => h i

theorem least_le {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (i : ι) : least f ≤ f i := by
  rw [least]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-! ## Partners -/

/-- A closing sign takes the last opening sign that has no partner yet. The list has one entry for each opening sign,
the last one first. The entry is `true` as long as the sign has no partner. -/
def closeLast : List Bool → List Bool
  | [] => []
  | true :: l => false :: l
  | false :: l => false :: closeLast l

/-- One sign of a row. An opening sign, 0, is new and has no partner. -/
def mark (l : List Bool) (e : Fin 2) : List Bool := if e = 0 then true :: l else closeLast l

/-- The opening signs of a row, the last one first, each with the answer whether it has no partner in the row. -/
def marks (y : List (Fin 2)) : List Bool := y.foldl mark []

/-- The opening sign between `u` and `w` is pending after `w`. It is the last one but as many as `w` has. -/
def PendingAfter (u w : List (Fin 2)) : Prop := (marks (u ++ 0 :: w))[w.count 0]? = some true

theorem length_closeLast (l : List Bool) : (closeLast l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [closeLast, ih]

theorem count_closeLast (l : List Bool) : (closeLast l).count true = l.count true - 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [closeLast, ih]

theorem closeLast_append (l r : List Bool) :
    closeLast (l ++ r) = if l.count true = 0 then l ++ closeLast r else closeLast l ++ r := by
  induction l with
  | nil => simp
  | cons b l ih =>
    cases b
    · simp only [List.cons_append, closeLast, ih]
      by_cases h : l.count true = 0 <;> simp [h]
    · simp [closeLast]

theorem length_foldl_mark (w : List (Fin 2)) : ∀ l : List Bool, (w.foldl mark l).length = l.length + w.count 0 := by
  induction w with
  | nil => simp
  | cons e w ih =>
    intro l
    rw [List.foldl_cons, ih]
    rcases Survival.fin2_cases e with rfl | rfl
    · simp [mark]; omega
    · simp [mark, length_closeLast]

/-- An opening sign with a partner keeps it. -/
theorem closed_stays (w : List (Fin 2)) : ∀ l r : List Bool,
    (w.foldl mark (l ++ false :: r))[l.length + w.count 0]? = some false := by
  induction w with
  | nil => simp
  | cons e w ih =>
    intro l r
    rcases Survival.fin2_cases e with rfl | rfl
    · have := ih (true :: l) r
      rw [List.foldl_cons, show mark (l ++ false :: r) 0 = (true :: l) ++ false :: r from rfl]
      rw [← this]
      congr 1
      simp
      omega
    · rw [List.foldl_cons, show mark (l ++ false :: r) 1 = closeLast (l ++ false :: r) from rfl, closeLast_append]
      by_cases h : l.count true = 0
      · rw [ite_eq_left h]
        simpa [closeLast] using ih l (closeLast r)
      · rw [ite_eq_right h]
        simpa [length_closeLast] using ih (closeLast l) r

/-- An opening sign has no partner if and only if at no later place more signs have closed than opened, where the signs
without a partner between the two places count as opened. -/
theorem open_iff (w : List (Fin 2)) : ∀ l r : List Bool,
    (w.foldl mark (l ++ true :: r))[l.length + w.count 0]? = some true ↔
      ∀ v, v <+: w → v.count 1 ≤ v.count 0 + l.count true := by
  induction w with
  | nil =>
    intro l r
    simp
  | cons e w ih =>
    intro l r
    rcases Survival.fin2_cases e with rfl | rfl
    · rw [List.foldl_cons, show mark (l ++ true :: r) 0 = (true :: l) ++ true :: r from rfl]
      have e1 : l.length + (0 :: w).count 0 = (true :: l).length + w.count 0 := by simp; omega
      rw [e1, ih]
      constructor
      · intro h v hv
        rcases List.prefix_cons_iff.1 hv with rfl | ⟨t, rfl, ht⟩
        · simp
        · have := h t ht
          simp at this ⊢
          omega
      · intro h v hv
        have := h (0 :: v) (List.prefix_cons_iff.2 (.inr ⟨v, rfl, hv⟩))
        simp at this ⊢
        omega
    · rw [List.foldl_cons, show mark (l ++ true :: r) 1 = closeLast (l ++ true :: r) from rfl, closeLast_append]
      by_cases h : l.count true = 0
      · rw [ite_eq_left h]
        have c := closed_stays w l r
        have e1 : l.length + (1 :: w).count 0 = l.length + w.count 0 := by simp
        rw [e1, show closeLast (true :: r) = false :: r from rfl, c]
        constructor
        · intro hf; simp at hf
        · intro hv
          have := hv [1] (List.prefix_cons_iff.2 (.inr ⟨[], rfl, List.nil_prefix⟩))
          simp [h] at this
      · rw [ite_eq_right h]
        have e1 : l.length + (1 :: w).count 0 = (closeLast l).length + w.count 0 := by simp [length_closeLast]
        rw [e1, ih, count_closeLast]
        constructor
        · intro hl v hv
          rcases List.prefix_cons_iff.1 hv with rfl | ⟨t, rfl, ht⟩
          · simp
          · have := hl t ht
            simp at this ⊢
            omega
        · intro hl v hv
          have := hl (1 :: v) (List.prefix_cons_iff.2 (.inr ⟨v, rfl, hv⟩))
          simp at this ⊢
          omega

theorem pendingAfter_iff (u w : List (Fin 2)) : PendingAfter u w ↔ ∀ v, v <+: w → v.count 1 ≤ v.count 0 := by
  have h := open_iff w [] (u.foldl mark [])
  simp only [List.length_nil, Nat.zero_add, List.nil_append, List.count_nil, Nat.add_zero] at h
  rw [← h, PendingAfter, marks, List.foldl_append, List.foldl_cons]
  rfl

/-! ## The two rows -/

/-- The height of a row at its end: the number of its opening signs minus the number of its closing signs. -/
def height (y : List (Fin 2)) : ℤ := y.count 0 - y.count 1

abbrev rowTwo := Entropy.rowTwo

theorem count_rowOne (z : List (Fin 4)) : (rowOne z).count 0 = z.count 0 ∧ (rowOne z).count 1 = z.count 1 := by
  induction z with
  | nil => simp [rowOne]
  | cons e z ih =>
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl <;> simp_all [rowOne]

theorem count_rowTwo (z : List (Fin 4)) : (rowTwo z).count 0 = z.count 2 ∧ (rowTwo z).count 1 = z.count 3 := by
  induction z with
  | nil => simp [rowTwo, Entropy.rowTwo]
  | cons e z ih =>
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl <;> simp_all [rowTwo, Entropy.rowTwo]

theorem rowOne_append (u v : List (Fin 4)) : rowOne (u ++ v) = rowOne u ++ rowOne v := List.filterMap_append

theorem rowTwo_append (u v : List (Fin 4)) : rowTwo (u ++ v) = rowTwo u ++ rowTwo v := List.filterMap_append

theorem height_append (u v : List (Fin 2)) : height (u ++ v) = height u + height v := by
  simp only [height, List.count_append]
  push_cast
  ring

/-- The first row of a word begins with the first rows of the beginnings of the word, and with nothing else. -/
theorem prefix_rowOne (w : List (Fin 4)) : ∀ v, v <+: rowOne w ↔ ∃ t, t <+: w ∧ v = rowOne t := by
  induction w with
  | nil => intro v; simp [rowOne]
  | cons e w ih =>
    intro v
    have c : rowOne (e :: w) = rowOne [e] ++ rowOne w := rowOne_append [e] w
    constructor
    · intro hv
      rw [c] at hv
      by_cases h : ∃ t, v = rowOne [e] ++ t
      · obtain ⟨t, rfl⟩ := h
        obtain ⟨s, hs, rfl⟩ := (ih t).1 ((List.prefix_append_right_inj _).1 hv)
        exact ⟨e :: s, List.prefix_cons_iff.2 (.inr ⟨s, rfl, hs⟩), (rowOne_append [e] s).symm⟩
      · refine ⟨[], List.nil_prefix, ?_⟩
        rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
        · rcases List.prefix_cons_iff.1 (show v <+: 0 :: rowOne w from hv) with rfl | ⟨t, rfl, _⟩
          · rfl
          · exact absurd ⟨t, rfl⟩ h
        · rcases List.prefix_cons_iff.1 (show v <+: 1 :: rowOne w from hv) with rfl | ⟨t, rfl, _⟩
          · rfl
          · exact absurd ⟨t, rfl⟩ h
        · exact absurd ⟨v, rfl⟩ h
        · exact absurd ⟨v, rfl⟩ h
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨s, hs⟩ := ht
      rw [← hs, rowOne_append]
      exact List.prefix_append _ _

/-! ## The definition -/

/-- **Definition (Legal words).** (L1): each b that is not the first letter comes directly after a or b, and each c
that is not the last letter comes directly before c or d. (L2): as long as an a is pending, the height of the second
row is at least the height that it had at this a. The word is cut at the a and at the later place. -/
structure LegalWord (z : List (Fin 4)) : Prop where
  before_b : ∀ u e v, z = u ++ e :: 1 :: v → e = 0 ∨ e = 1
  after_c : ∀ u e v, z = u ++ 2 :: e :: v → e = 2 ∨ e = 3
  heights : ∀ u w v, z = u ++ 0 :: w ++ v → PendingAfter (rowOne u) (rowOne w) →
    height (rowTwo u) ≤ height (rowTwo (u ++ 0 :: w))

/-- An a and the word after it, at a place where the a is pending. -/
theorem pendingAfter_letters (u : List (Fin 2)) (w : List (Fin 4)) : PendingAfter u (rowOne w) ↔
    ∀ v, v <+: 0 :: w → v ≠ [] → v.count 1 < v.count 0 := by
  rw [pendingAfter_iff]
  constructor
  · intro h v hv hne
    rcases List.prefix_cons_iff.1 hv with rfl | ⟨t, rfl, ht⟩
    · exact absurd rfl hne
    · have := h (rowOne t) ((prefix_rowOne w _).2 ⟨t, ht, rfl⟩)
      rw [(count_rowOne t).1, (count_rowOne t).2] at this
      simp
      omega
  · intro h v hv
    obtain ⟨t, ht, rfl⟩ := (prefix_rowOne w _).1 hv
    have := h (0 :: t) (List.prefix_cons_iff.2 (.inr ⟨t, rfl, ht⟩)) (by simp)
    rw [(count_rowOne t).1, (count_rowOne t).2]
    simp at this
    omega

theorem height_step (u w : List (Fin 4)) : height (rowTwo u) ≤ height (rowTwo (u ++ 0 :: w)) ↔
    (0 :: w).count 3 ≤ (0 :: w).count 2 := by
  rw [rowTwo_append, height_append, height, height, (count_rowTwo (0 :: w)).1, (count_rowTwo (0 :: w)).2]
  omega

/-- The definition of the paper and that of the library agree. -/
theorem legal_iff (z : List (Fin 4)) : Legal z ↔ LegalWord z := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro u e v rfl
      have hi : [e, 1] <:+: u ++ e :: 1 :: v := ⟨u, v, by simp⟩
      rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
      · exact absurd (.inl rfl) (h _ hi)
      · exact absurd (.inr (.inl rfl)) (h _ hi)
    · rintro u e v rfl
      have hi : [2, e] <:+: u ++ 2 :: e :: v := ⟨u, v, by simp⟩
      rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
      · exact absurd (.inr (.inr (.inl rfl))) (h _ hi)
      · exact absurd (.inl rfl) (h _ hi)
      · exact .inl rfl
      · exact .inr rfl
    · rintro u w v rfl hp
      rw [height_step]
      by_contra hc
      exact h (0 :: w) ⟨u, v, by simp⟩
        (.inr (.inr (.inr ⟨rfl, (pendingAfter_letters _ w).1 hp, not_le.1 hc⟩)))
  · rintro h w ⟨u, v, e⟩ bad
    rcases bad with rfl | rfl | rfl | ⟨h0, hp, hc⟩
    · exact absurd (h.before_b u 2 v (by rw [← e]; simp)) (by decide)
    · exact absurd (h.before_b u 3 v (by rw [← e]; simp)) (by decide)
    · exact absurd (h.after_c u 0 v (by rw [← e]; simp)) (by decide)
    · cases w with
      | nil => simp at h0
      | cons a w =>
        obtain rfl : a = 0 := by simpa using h0
        have := h.heights u w v (by rw [← e]) ((pendingAfter_letters _ w).2 hp)
        exact absurd ((height_step u w).1 this) (not_le.2 hc)

/-- A part of a legal word is legal. -/
theorem Legal.part {z w : List (Fin 4)} (h : Legal z) (hw : w <:+: z) : Legal w :=
  fun v hv => h v (hv.trans hw)

/-- **Formula `eq:nopending`.** If the second row of a legal word is lower at its last letter d than at all places
before, then no a of the word is pending at its end. -/
theorem eq_nopending {z : List (Fin 4)} (h : Legal (z ++ [3]))
    (low : ∀ v, v <+: z → height (rowTwo (z ++ [3])) < height (rowTwo v)) (u w : List (Fin 4))
    (e : z ++ [3] = u ++ 0 :: w) : ¬ PendingAfter (rowOne u) (rowOne w) := by
  intro hp
  have h1 := ((legal_iff _).1 h).heights u w [] (by simpa using e) hp
  rw [← e] at h1
  have hu : u <+: z := by
    have hl := congrArg List.length e
    simp at hl
    exact List.prefix_of_prefix_length_le ⟨0 :: w, e.symm⟩ (List.prefix_append z [3]) (by omega)
  exact absurd h1 (not_le.2 (low u hu))

/-! ## The automaton of the library -/

open Survival (Fits)

theorem fits_prefix (u : List (Fin 4)) : ∀ {v p m st}, Fits p m st (u ++ v) → Fits p m st u := by
  induction u with
  | nil => intro v p m st _; trivial
  | cons e u ih =>
    intro v p m st h
    rw [List.cons_append] at h
    unfold Fits at h ⊢
    split_ifs at h ⊢
    · exact ⟨h.1, ih h.2⟩
    · refine ⟨h.1, h.2.1, ?_⟩
      cases st with
      | nil => exact ih h.2.2
      | cons n st => exact ih h.2.2
    · exact ih h
    · exact ⟨h.1, ih h.2⟩

theorem fits_drop (u : List (Fin 4)) : ∀ {v p m st}, Fits p m st (u ++ v) → ∃ p' m' st', Fits p' m' st' v := by
  induction u with
  | nil => intro v p m st h; exact ⟨p, m, st, h⟩
  | cons e u ih =>
    intro v p m st h
    rw [List.cons_append] at h
    unfold Fits at h
    split_ifs at h
    · exact ih h.2
    · cases st with
      | nil => exact ih h.2.2
      | cons n st => exact ih h.2.2
    · exact ih h
    · exact ih h.2

/-- As long as an entry of the stack stays, the second row can only use the reserves above it. -/
theorem fits_reserve (w : List (Fin 4)) : ∀ (p : Fin 4) (m : ℕ∞) (l : List ℕ∞) (n : ℕ∞) (st : List ℕ∞),
    Fits p m (l ++ n :: st) w → (∀ v, v <+: w → v.count 1 ≤ v.count 0 + l.length) →
      (w.count 3 : ℕ∞) ≤ w.count 2 + (m + l.sum) := by
  induction w with
  | nil => intro p m l n st _ _; simp
  | cons e w ih =>
    intro p m l n st h hv
    have hv' : ∀ v, v <+: w → (e :: v).count 1 ≤ (e :: v).count 0 + l.length := fun v hv' =>
      hv _ (List.prefix_cons_iff.2 (.inr ⟨v, rfl, hv'⟩))
    unfold Fits at h
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · rw [ite_eq_left rfl] at h
      have := ih 0 0 (m :: l) n st h.2 fun v hw => by
        have := hv' v hw
        simp at this ⊢
        omega
      simpa using this
    · rw [ite_eq_right (by decide), ite_eq_left rfl] at h
      cases l with
      | nil =>
        have := hv' [] List.nil_prefix
        simp at this
      | cons k l =>
        have := ih 1 (m + k) l n st h.2.2 fun v hw => by
          have := hv' v hw
          simp at this ⊢
          omega
        simpa [add_assoc] using this
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at h
      have := ih 2 (m + 1) l n st h fun v hw => by simpa using hv' v hw
      simp only [List.count_cons, beq_iff_eq, Fin.reduceEq, ite_true, ite_false, add_zero]
      push_cast
      refine this.trans (le_of_eq ?_)
      ring
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h
      obtain ⟨k, rfl⟩ := (Survival.enat_cases m).resolve_left h.1
      rw [Survival.enat_pred] at h
      have := ih 3 k l n st h.2 fun v hw => by simpa using hv' v hw
      simp only [List.count_cons, beq_iff_eq, Fin.reduceEq, ite_true, ite_false, add_zero]
      push_cast
      calc (w.count 3 : ℕ∞) + 1 ≤ w.count 2 + (k + l.sum) + 1 := by gcongr
        _ = _ := by ring

theorem legal_of_fits {z : List (Fin 4)} (h : Fits 1 ⊤ [] z) : Legal z := by
  rintro w ⟨u, v, rfl⟩ bad
  obtain ⟨p, m, st, hf⟩ := fits_drop u (fits_prefix (u ++ w) h)
  rcases bad with rfl | rfl | rfl | ⟨h0, hp, hc⟩
  · simp [Fits] at hf
  · simp [Fits] at hf
  · simp [Fits] at hf
  · cases w with
    | nil => simp at h0
    | cons a w =>
      obtain rfl : a = 0 := by simpa using h0
      unfold Fits at hf
      rw [ite_eq_left rfl] at hf
      have := fits_reserve w 0 0 [] m st hf.2 fun v hv => by
        have := hp (0 :: v) (List.prefix_cons_iff.2 (.inr ⟨v, rfl, hv⟩)) (by simp)
        simp at this ⊢
        omega
      simp only [List.sum_nil, add_zero] at this
      have : w.count 3 ≤ w.count 2 := by exact_mod_cast this
      simp at hc
      omega

/-- A word is legal if and only if the automaton of the library accepts it. -/
theorem legal_iff_fits (z : List (Fin 4)) : Legal z ↔ Fits 1 ⊤ [] z :=
  ⟨fun h => Survival.fits_of_legal z [] 1 ⊤ [] (by decide) rfl (by simpa using h), legal_of_fits⟩

/-- The same after one more letter a in front. -/
theorem legal_open_iff (z : List (Fin 4)) : Legal (0 :: z) ↔ Fits 0 0 [⊤] z := by
  rw [legal_iff_fits]
  simp [Fits]

/-! ## The bound for all rows -/

variable (R : Reader)

/-- Formula `eq:rowbound`, a condition on the constant C: for every row x, also with unmatched signs, and every N the
sum of W(z) over the legal words z of length N with the first row x is at most C V(x). -/
def RowBound (C : ℝ) : Prop := ∀ (N : ℕ) (x : List (Fin 2)),
  ∑ z : Fin N → Fin 4, (if LegalWord (List.ofFn z) ∧ rowOne (List.ofFn z) = x then weight R 0 (List.ofFn z) else 0) ≤
    C * price R 0 x

theorem rowBound_iff (C : ℝ) : RowBound R C ↔ SurvivalBound R C := by simp only [RowBound, SurvivalBound, legal_iff]

theorem RowBound.pos {C : ℝ} (h : RowBound R C) : 0 < C := by
  have := h 0 []
  have legal : LegalWord [] := ⟨by simp, by simp, by simp⟩
  simp [legal, rowOne, weight, price] at this
  linarith

end PaperUpper

/-- info: 'PaperUpper.legal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.legal_iff

/-- info: 'PaperUpper.eq_nopending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_nopending
