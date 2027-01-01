module

public import Tests.Paper.Upper.OneGap

@[expose] public section

/-! # The survival of a forest

The lemma on the survival of a forest with formula `eq:survival`. -/

noncomputable section
open Growth1324.Upper Finset
open Growth1324.Upper.Survival (enc)
open scoped Classical

namespace PaperUpper

variable (R : Reader)

/-- ℛ(F): the legal words with the first row ⟨F⟩ that are empty or end with b. -/
def ReadsForest (F : Domino.Forest) (z : List (Fin 4)) : Prop :=
  Legal z ∧ rowOne z = enc F ∧ (z = [] ∨ z.getLast? = some 1)

/-- The word of a forest is empty or ends with a closing sign. -/
theorem enc_last (F : Domino.Forest) : enc F = [] ∨ ∃ t, enc F = t ++ [1] := by
  induction F with
  | nil => exact .inl rfl
  | node c f _ ih =>
    refine .inr ?_
    rcases ih with h | ⟨t, h⟩
    · exact ⟨0 :: enc c, by simp [enc, h]⟩
    · exact ⟨0 :: (enc c ++ 1 :: t), by simp [enc, h]⟩

theorem closed_iff {F : Domino.Forest} {z : List (Fin 4)} (h : rowOne z = enc F) (p : Fin 4) (hp : p = 0 ∨ p = 1) :
    (z = [] ∨ z.getLast? = some 1) ↔ z.getLast?.getD p ≠ 2 ∧ z.getLast?.getD p ≠ 3 := by
  rcases List.eq_nil_or_concat z with rfl | ⟨u, e, rfl⟩
  · rcases hp with rfl | rfl <;> simp
  · rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · exfalso
      rw [List.concat_eq_append, rowOne_append] at h
      rcases enc_last F with h0 | ⟨t, h0⟩
      · rw [h0] at h
        simp [rowOne] at h
      · rw [h0] at h
        have := congrArg List.getLast? h
        simp [rowOne] at this
    all_goals simp

theorem hasSum_forest (F : Domino.Forest) (p : Fin 4) (hp : p = 0 ∨ p = 1) (m : ℕ∞) (st : List ℕ∞) (i : Mask)
    {Q : List (Fin 4) → Prop}
    (hQ : ∀ z, Q z ↔ rowOne z = enc F ∧ (z = [] ∨ z.getLast? = some 1) ∧ Survival.Fits p m st z) :
    HasSum (fun z : {z // Q z} => weight R i z) (Survival.read R F Survival.one m i) := by
  have hp2 : p ≠ 2 := by rcases hp with rfl | rfl <;> decide
  have hp3 : p ≠ 3 := by rcases hp with rfl | rfl <;> decide
  have h := hasSum_rest False R (fun _ => 1) p hp2 hp3 (enc F) m st i
  rw [run_forest] at h
  have e : (fun n => endValue False R (fun _ => 1) n st) = Survival.one := by
    funext n j
    simp [endValue, Survival.one]
  rw [e] at h
  have h' := hasSum_words (F := fun z => term R (fun _ => 1) i z) h (Q := Q) fun z => by
    rw [hQ, rest_iff_fits False (fun h => h)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, h1, (closed_iff h1 p hp).1 h2⟩
    · rintro ⟨h3, h1, h2⟩
      exact ⟨h1, (closed_iff h1 p hp).2 h2, h3⟩
  simpa [term] using h'

/-- **Lemma (Survival), part (i).** Z_F(i) is the sum of W_i(z) over all z in ℛ(F). The series converges. -/
theorem lemma_forestsurvival_i (F : Domino.Forest) (i : Mask) :
    HasSum (fun z : {z // ReadsForest F z} => weight R i z) (free R F i) := by
  have e := Survival.equations R
  have h := hasSum_forest R F 1 (.inr rfl) ⊤ [] i (Q := ReadsForest F) fun z => by
    rw [ReadsForest, legal_iff_fits]
    tauto
  have v := congrFun (Survival.free_eq_read e.descents e.token_step e.free_nil e.free_node F) i
  rw [v]
  exact h

/-- **Lemma (Survival), part (ii).** U_F(i) is the sum of W_i(z) over those z in ℛ(F) for which az is legal. -/
theorem lemma_forestsurvival_ii (F : Domino.Forest) (i : Mask) :
    HasSum (fun z : {z // ReadsForest F z ∧ Legal (0 :: z)} => weight R i z) (child R F i) := by
  have h := hasSum_forest R F 0 (.inl rfl) 0 [⊤] i (Q := fun z => ReadsForest F z ∧ Legal (0 :: z)) fun z => by
    rw [ReadsForest, ← legal_open_iff]
    constructor
    · rintro ⟨⟨_, h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨Legal.part h3 ⟨[0], [], by simp⟩, h1, h2⟩, h3⟩
  rw [(Survival.equations R).child_eq F i]
  exact h

/-- Formula `eq:survival`, the definition of Z_F and U_F by recursion. The sums run over the cuts with J ≠ ∅. -/
theorem eq_survival :
    free R .nil = 1 ∧
    (∀ A B, free R (.node A B) = gap R (free R (A.join B) -
      (((cuts A).filter fun p => p.2 ≠ .nil).map fun p => drop R p.1 (free R (p.2.join B))).sum)) ∧
    ∀ F, child R F = free R F - (((cuts F).filter fun p => p.2 ≠ .nil).map fun p => drop R p.1 (free R p.2)).sum :=
  ⟨free_nil R, free_node R, child_eq R⟩

end PaperUpper

/-- info: 'PaperUpper.lemma_forestsurvival_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.lemma_forestsurvival_i

/-- info: 'PaperUpper.lemma_forestsurvival_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.lemma_forestsurvival_ii

/-- info: 'PaperUpper.eq_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_survival
