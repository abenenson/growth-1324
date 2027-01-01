module

public import Growth1324.Upper.Equations.Descents
public import Growth1324.Upper.Survival.Values
public import Tests.Paper.Upper.LegalWords

@[expose] public section

/-! # The states of the reader

The lemma on states. -/

noncomputable section
open Growth1324.Upper
open Growth1324.Upper.Survival (enc)
open scoped Classical

namespace PaperUpper

/-- The state that is reached from i when a row is read. -/
abbrev stateAfter := Entropy.run

theorem stateAfter_append (i : Mask) (v w : List (Fin 2)) :
    stateAfter i (v ++ w) = stateAfter (stateAfter i v) w := Entropy.run_append i v w

/-! ## Digits -/

theorem up_digit_zero : ∀ i : Mask, (up i).val.testBit 0 = true := by decide +kernel

theorem up_digit_succ : ∀ (i : Mask) (k : Fin 8), (up i).val.testBit (k.val + 1) = i.val.testBit k.val := by
  decide +kernel

theorem down_digit : ∀ (i : Mask) (k : Fin 9), (down i).val.testBit k.val = true ↔
    i.val.testBit k.val = true ∧ ∃ j : Fin 9, j.val < k.val ∧ i.val.testBit j.val = true := by decide +kernel

/-- A closing sign takes the first entry without a partner and leaves the others. -/
theorem closeLast_true (l : List Bool) : ∀ k : ℕ, (closeLast l)[k]? = some true ↔
    l[k]? = some true ∧ ∃ j < k, l[j]? = some true := by
  induction l with
  | nil => intro k; simp [closeLast]
  | cons b l ih =>
    intro k
    cases k with
    | zero => cases b <;> simp [closeLast]
    | succ k =>
      cases b
      · simp only [closeLast, List.getElem?_cons_succ, ih]
        refine and_congr_right fun _ => ⟨?_, ?_⟩
        · rintro ⟨j, hj, h⟩
          exact ⟨j + 1, by omega, by simpa using h⟩
        · rintro ⟨j, hj, h⟩
          cases j with
          | zero => simp at h
          | succ j => exact ⟨j, by omega, by simpa using h⟩
      · simp only [closeLast, List.getElem?_cons_succ]
        exact ⟨fun h => ⟨h, 0, by omega, by simp⟩, fun h => h.1⟩

theorem marks_snoc (y : List (Fin 2)) (e : Fin 2) : marks (y ++ [e]) = mark (marks y) e := by
  simp [marks]

/-- **Lemma (States), part (i).** The binary digit of the state with the value 2^k, for 0 ≤ k ≤ 8, is 1 if and only if
the row has at least k + 1 opening signs and the (k+1)st last of them is pending at the end of the row. -/
theorem lemma_states_i (y : List (Fin 2)) (k : ℕ) (hk : k ≤ 8) :
    (stateAfter 0 y).val.testBit k = true ↔ (marks y)[k]? = some true := by
  induction y using List.reverseRecOn generalizing k with
  | nil => simp [marks, Entropy.run]
  | append_singleton y e ih =>
    rw [marks_snoc, stateAfter_append]
    rcases Survival.fin2_cases e with rfl | rfl
    · change (up (stateAfter 0 y)).val.testBit k = true ↔ (true :: marks y)[k]? = some true
      cases k with
      | zero => exact iff_of_true (up_digit_zero _) rfl
      | succ k =>
        rw [up_digit_succ _ ⟨k, by omega⟩, List.getElem?_cons_succ]
        exact ih k (by omega)
    · change (down (stateAfter 0 y)).val.testBit k = true ↔ (closeLast (marks y))[k]? = some true
      rw [down_digit _ ⟨k, by omega⟩, closeLast_true]
      refine and_congr (ih k hk) ⟨?_, ?_⟩
      · rintro ⟨j, hj, h⟩
        exact ⟨j.val, hj, (ih j.val (by omega)).1 h⟩
      · rintro ⟨j, hj, h⟩
        exact ⟨⟨j, by omega⟩, hj, (ih j (by omega)).2 h⟩

/-! ## The last seventeen signs -/

/-- The entries of the signs of w do not depend on what stands before w. -/
theorem foldl_mark_split (w : List (Fin 2)) : ∀ l : List Bool, ∃ r : List Bool, w.foldl mark l = marks w ++ r := by
  induction w using List.reverseRecOn with
  | nil => intro l; exact ⟨l, rfl⟩
  | append_singleton w e ih =>
    intro l
    obtain ⟨r, hr⟩ := ih l
    rw [List.foldl_append, hr, marks_snoc]
    rcases Survival.fin2_cases e with rfl | rfl
    · exact ⟨r, rfl⟩
    · change ∃ r', closeLast (marks w ++ r) = closeLast (marks w) ++ r'
      rw [closeLast_append]
      by_cases h : (marks w).count true = 0
      · rw [ite_eq_left h]
        refine ⟨closeLast r, ?_⟩
        have : closeLast (marks w) = marks w := by
          have := closeLast_append (marks w) []
          rw [ite_eq_left h] at this
          simpa [closeLast] using this
        rw [this]
      · rw [ite_eq_right h]
        exact ⟨r, rfl⟩

theorem length_marks (w : List (Fin 2)) : (marks w).length = w.count 0 := by
  simpa [marks] using length_foldl_mark w []

/-- After seventeen signs an older sign is not among the last nine, or it has a partner. -/
theorem late_digit (w : List (Fin 2)) (hw : 17 ≤ w.length) (l : List Bool) (k : ℕ) (hk : k ≤ 8) :
    (w.foldl mark l)[k]? = some true ↔ (marks w)[k]? = some true := by
  by_cases h : k < w.count 0
  · obtain ⟨r, hr⟩ := foldl_mark_split w l
    rw [hr, List.getElem?_append_left (by rwa [length_marks])]
  · have none : (marks w)[k]? = none := List.getElem?_eq_none (by rw [length_marks]; omega)
    rw [none]
    refine ⟨fun hf => ?_, fun hf => by simp at hf⟩
    exfalso
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    have total : w.count 0 + w.count 1 = w.length := by
      clear hf hw none h hk
      induction w with
      | nil => rfl
      | cons e w ih => rcases Survival.fin2_cases e with rfl | rfl <;> simp <;> omega
    by_cases hj : j < l.length
    · have cut : l = l.take j ++ l[j] :: l.drop (j + 1) := by simp
      have len : (l.take j).length = j := by simp; omega
      cases hb : l[j] with
      | false =>
        have := closed_stays w (l.take j) (l.drop (j + 1))
        rw [← hb, ← cut, len, Nat.add_comm, hf] at this
        simp [hb] at this
      | true =>
        have e : l = l.take j ++ true :: l.drop (j + 1) := by
          rw [← hb]
          exact cut
        have := (open_iff w (l.take j) (l.drop (j + 1))).1 (by rw [← e, len, Nat.add_comm, hf]) w
          List.prefix_rfl
        have c : (l.take j).count true ≤ j := List.count_le_length.trans len.le
        omega
    · rw [List.getElem?_eq_none (by rw [length_foldl_mark]; omega)] at hf
      simp at hf

theorem mask_ext {i j : Mask} (h : ∀ k ≤ 8, i.val.testBit k = true ↔ j.val.testBit k = true) : i = j := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k ≤ 8
  · exact Bool.eq_iff_iff.2 (h k hk)
  · have big : 512 ≤ 2 ^ k := by
      calc 512 = 2 ^ 9 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (i.isLt.trans_le big), Nat.testBit_lt_two_pow (j.isLt.trans_le big)]

/-- **Lemma (States), part (ii).** The state depends only on the last 17 signs of the row. -/
theorem lemma_states_ii (y y' : List (Fin 2)) (hy : 17 ≤ y.length) (hy' : 17 ≤ y'.length)
    (same : y.drop (y.length - 17) = y'.drop (y'.length - 17)) : stateAfter 0 y = stateAfter 0 y' := by
  have key : ∀ x : List (Fin 2), 17 ≤ x.length → ∀ k ≤ 8, (stateAfter 0 x).val.testBit k = true ↔
      (marks (x.drop (x.length - 17)))[k]? = some true := by
    intro x hx k hk
    rw [lemma_states_i x k hk,
      ← late_digit (x.drop (x.length - 17)) (by simp; omega) (marks (x.take (x.length - 17))) k hk]
    rw [marks, marks, ← List.foldl_append, List.take_append_drop]
  exact mask_ext fun k hk => by rw [key y hy k hk, key y' hy' k hk, same]

/-! ## A forest and one more closing sign -/

theorem stateAfter_enc (F : Domino.Forest) : ∀ i, stateAfter i (enc F) = pass i F := by
  induction F with
  | nil => intro i; rfl
  | node c f ic ih =>
    intro i
    change stateAfter (up i) (enc c ++ 1 :: enc f) = _
    rw [stateAfter_append, ic]
    change stateAfter (down (pass (up i) c)) (enc f) = _
    rw [ih]
    rfl

/-- The first claim of part (iii) of the lemma on states: a forest with g vertices and one more closing sign lead from
i to i₍g₎. -/
theorem stateAfter_forest (G : Domino.Forest) (i : Mask) : stateAfter i (enc G ++ [1]) = fall (size G) i := by
  rw [stateAfter_append, stateAfter_enc]
  change down (pass i G) = _
  rw [Survival.pass_eq, Survival.down_double_iter, ← Survival.fall_eq]

/-- **Lemma (States), part (iii).** If the word of a forest with g vertices and one more closing sign are read from
any state i, then the state i₍g₎ is reached. If it is not 0, then g ≤ 7. -/
theorem lemma_states_iii (G : Domino.Forest) (i : Mask) :
    stateAfter i (enc G ++ [1]) = fall (size G) i ∧ (fall (size G) i ≠ 0 → size G ≤ 7) :=
  ⟨stateAfter_forest G i, fun h => by
    by_contra hg
    exact h (fall_far (by omega) i)⟩

/-- **Lemma (States).** All three parts. -/
theorem lemma_states :
    (∀ (y : List (Fin 2)) (k : ℕ), k ≤ 8 →
      ((stateAfter 0 y).val.testBit k = true ↔ (marks y)[k]? = some true)) ∧
    (∀ y y' : List (Fin 2), 17 ≤ y.length → 17 ≤ y'.length →
      y.drop (y.length - 17) = y'.drop (y'.length - 17) → stateAfter 0 y = stateAfter 0 y') ∧
    ∀ (G : Domino.Forest) (i : Mask),
      stateAfter i (enc G ++ [1]) = fall (size G) i ∧ (fall (size G) i ≠ 0 → size G ≤ 7) :=
  ⟨lemma_states_i, lemma_states_ii, lemma_states_iii⟩

end PaperUpper

/-- info: 'PaperUpper.lemma_states' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.lemma_states
