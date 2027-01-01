module

public import Tests.Paper.Upper.LegalWords

@[expose] public section

/-! # The total weight of texts

Formula `eq:kraft`: the weights W_i(z) of texts at a row, none of which is a beginning of another one, add up
to at most one. -/

noncomputable section
open Growth1324.Upper Finset
open scoped Classical

namespace PaperUpper

/-- A text at the row x: a word with (L1) that does not end with c and whose first row is a beginning of x, followed
in x by an opening sign or by nothing. -/
structure TextAt (x : List (Fin 2)) (z : List (Fin 4)) : Prop where
  before_b : ∀ u e v, z = u ++ e :: 1 :: v → e = 0 ∨ e = 1
  after_c : ∀ u v, z = u ++ 2 :: v → ∃ e v', v = e :: v' ∧ (e = 2 ∨ e = 3)
  row : ∃ y, x = rowOne z ++ y ∧ (y = [] ∨ ∃ y', y = 0 :: y')

/-- The same for the rest of a text, if p is the letter before it and x is the rest of the row. -/
def Text : Fin 4 → List (Fin 2) → List (Fin 4) → Prop
  | p, x, [] => p ≠ 2 ∧ (x = [] ∨ x.head? = some 0)
  | p, x, e :: z =>
    if e = 0 then p ≠ 2 ∧ x.head? = some 0 ∧ Text 0 x.tail z
    else if e = 1 then p ≠ 2 ∧ p ≠ 3 ∧ x.head? = some 1 ∧ Text 1 x.tail z
    else Text e x z

/-- No word of the set is a beginning of another one. -/
def PrefixFree (W : Set (List (Fin 4))) : Prop := ∀ z ∈ W, ∀ z' ∈ W, z <+: z' → z = z'

variable (R : Reader)

theorem weight_a (i : Mask) (z : List (Fin 4)) : weight R i (0 :: z) = R.α * weight R i z := by simp [weight]
theorem weight_b (i : Mask) (z : List (Fin 4)) : weight R i (1 :: z) = weight R i z := by simp [weight]
theorem weight_c (i : Mask) (z : List (Fin 4)) : weight R i (2 :: z) = R.q i * weight R (up i) z := by simp [weight]
theorem weight_d (i : Mask) (z : List (Fin 4)) :
    weight R i (3 :: z) = R.s * (1 - R.q i) * weight R (down i) z := by simp [weight]

/-- The words of W that begin with e, without this letter. -/
def after (e : Fin 4) (W : Finset (List (Fin 4))) : Finset (List (Fin 4)) :=
  W.preimage (List.cons e) (List.cons_injective.injOn)

theorem mem_after {e : Fin 4} {W : Finset (List (Fin 4))} {z : List (Fin 4)} : z ∈ after e W ↔ e :: z ∈ W :=
  Finset.mem_preimage

theorem sum_first {W : Finset (List (Fin 4))} (h : [] ∉ W) (f : List (Fin 4) → ℝ) :
    ∑ z ∈ W, f z = ∑ e : Fin 4, ∑ z ∈ after e W, f (e :: z) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.1 :: x.2) ?_ ?_ ?_ ?_
  · rintro ⟨e, z⟩ hz
    exact mem_after.1 (Finset.mem_sigma.1 hz).2
  · rintro ⟨e, z⟩ _ ⟨e', z'⟩ _ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · intro z hz
    cases z with
    | nil => exact absurd hz h
    | cons e z => exact ⟨⟨e, z⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, mem_after.2 hz⟩, rfl⟩
  · intro _ _
    rfl

/-- The largest total weight, by the letter before and the rest of the row. -/
def room (p : Fin 4) (x : List (Fin 2)) : ℝ :=
  if x.head? = some 1 ∧ (p = 2 ∨ p = 3) then 0 else if p = 2 then R.s else 1

theorem room_nonneg (p : Fin 4) (x : List (Fin 2)) : 0 ≤ room R p x := by
  have := R.s_pos.le
  unfold room
  split_ifs <;> first | exact le_rfl | assumption | exact zero_le_one

theorem room_le (p : Fin 4) (x : List (Fin 2)) : room R p x ≤ 1 := by
  have := R.s_lt.le
  unfold room
  split_ifs <;> first | exact zero_le_one | assumption | exact le_rfl

theorem weight_sum_le (n : ℕ) : ∀ (p : Fin 4) (x : List (Fin 2)) (i : Mask) (W : Finset (List (Fin 4))),
    (∀ z ∈ W, z.length ≤ n) → (∀ z ∈ W, Text p x z) → PrefixFree W → ∑ z ∈ W, weight R i z ≤ room R p x := by
  induction n with
  | zero =>
    intro p x i W hn hW _
    have sub : W ⊆ {[]} := fun z hz => Finset.mem_singleton.2 (List.length_eq_zero_iff.1 (Nat.le_zero.1 (hn z hz)))
    rcases Finset.subset_singleton_iff.1 sub with rfl | rfl
    · simpa using room_nonneg R p x
    · have h := hW [] (Finset.mem_singleton_self _)
      have hx : ¬(x.head? = some 1 ∧ (p = 2 ∨ p = 3)) := by
        rcases h.2 with rfl | h0
        · simp
        · simp [h0]
      have full : room R p x = 1 := by rw [room, ite_eq_right hx, ite_eq_right h.1]
      simp [full, weight]
  | succ n ih =>
    intro p x i W hn hW free
    by_cases h0 : [] ∈ W
    · have only : W = {[]} := Finset.eq_singleton_iff_unique_mem.2
        ⟨h0, fun z hz => (free [] h0 z hz List.nil_prefix).symm⟩
      subst only
      have h := hW [] h0
      have hx : ¬(x.head? = some 1 ∧ (p = 2 ∨ p = 3)) := by
        rcases h.2 with rfl | h0
        · simp
        · simp [h0]
      have full : room R p x = 1 := by rw [room, ite_eq_right hx, ite_eq_right h.1]
      simp [full, weight]
    have q0 := R.q_pos i
    have q1 := Survival.cl_pos R i
    have s0 := R.s_pos
    have s1 := R.s_lt
    have a0 := Survival.α_pos R
    have a1 := Survival.α_add R
    have len : ∀ e, ∀ z ∈ after e W, z.length ≤ n := fun e z hz => by
      have := hn _ (mem_after.1 hz)
      simpa using this
    have pf : ∀ e, PrefixFree (after e W : Set (List (Fin 4))) := fun e z hz z' hz' hzz => by
      have := free _ (mem_after.1 hz) _ (mem_after.1 hz') (List.prefix_cons_iff.2 (.inr ⟨z, rfl, hzz⟩))
      simpa using this
    have empty : ∀ e, (∀ z ∈ after e W, False) → ∀ f : List (Fin 4) → ℝ, ∑ z ∈ after e W, f z = 0 := fun e h f => by
      rw [Finset.eq_empty_of_forall_notMem fun z hz => h z hz, Finset.sum_empty]
    rw [sum_first h0, Fin.sum_univ_four]
    simp only [weight_a, weight_b, weight_c, weight_d, ← Finset.mul_sum]
    have tc := ih 2 x (up i) (after 2 W) (len 2) (fun z hz => by simpa [Text] using hW _ (mem_after.1 hz)) (pf 2)
    have td := ih 3 x (down i) (after 3 W) (len 3) (fun z hz => by simpa [Text] using hW _ (mem_after.1 hz)) (pf 3)
    have ta : (∑ z ∈ after 0 W, weight R i z) ≤ if p ≠ 2 ∧ x.head? = some 0 then 1 else 0 := by
      split_ifs with h
      · exact (ih 0 x.tail i (after 0 W) (len 0)
          (fun z hz => (by simpa [Text] using hW _ (mem_after.1 hz) : _ ∧ _ ∧ _).2.2) (pf 0)).trans (room_le R _ _)
      · refine (empty 0 (fun z hz => h ?_) _).le
        have := hW _ (mem_after.1 hz)
        simp only [Text, ite_true] at this
        exact ⟨this.1, this.2.1⟩
    have tb : (∑ z ∈ after 1 W, weight R i z) ≤ if (p ≠ 2 ∧ p ≠ 3) ∧ x.head? = some 1 then 1 else 0 := by
      split_ifs with h
      · exact (ih 1 x.tail i (after 1 W) (len 1)
          (fun z hz => (by simpa [Text] using hW _ (mem_after.1 hz) : _ ∧ _ ∧ _ ∧ _).2.2.2) (pf 1)).trans
          (room_le R _ _)
      · refine (empty 1 (fun z hz => h ?_) _).le
        have := hW _ (mem_after.1 hz)
        simp only [Text, one_ne_zero, ite_false, ite_true] at this
        exact ⟨⟨this.1, this.2.1⟩, this.2.2.1⟩
    have tc' := mul_le_mul_of_nonneg_left tc q0.le
    have td' := mul_le_mul_of_nonneg_left td (mul_pos s0 q1).le
    have ta' := mul_le_mul_of_nonneg_left ta a0.le
    by_cases hx : x.head? = some 1
    · have r2 : room R 2 x = 0 := by simp [room, hx]
      have r3 : room R 3 x = 0 := by simp [room, hx]
      have n0 : ¬(p ≠ 2 ∧ x.head? = some 0) := by simp [hx]
      rw [r2, mul_zero] at tc'
      rw [r3, mul_zero] at td'
      rw [ite_eq_right n0, mul_zero] at ta'
      by_cases hp : p = 2 ∨ p = 3
      · have n1 : ¬((p ≠ 2 ∧ p ≠ 3) ∧ x.head? = some 1) := by tauto
        rw [ite_eq_right n1] at tb
        rw [show room R p x = 0 by simp [room, hx, hp]]
        linarith
      · rw [not_or] at hp
        rw [ite_eq_left ⟨hp, hx⟩] at tb
        rw [show room R p x = 1 by simp [room, hp]]
        linarith
    · have r2 : room R 2 x = R.s := by simp [room, hx]
      have r3 : room R 3 x = 1 := by simp [room, hx]
      have n1 : ¬((p ≠ 2 ∧ p ≠ 3) ∧ x.head? = some 1) := by simp [hx]
      rw [r2] at tc'
      rw [r3, mul_one] at td'
      rw [ite_eq_right n1] at tb
      by_cases hp : p = 2
      · rw [ite_eq_right (by simp [hp]), mul_zero] at ta'
        rw [show room R p x = R.s by simp [room, hx, hp]]
        nlinarith
      · rw [show room R p x = 1 by simp [room, hx, hp]]
        have : R.α * (if p ≠ 2 ∧ x.head? = some 0 then 1 else 0) ≤ R.α := by split_ifs <;> linarith
        nlinarith

/-- Texts from any letter before, for finite and infinite sets. -/
theorem weight_summable (p : Fin 4) (x : List (Fin 2)) (i : Mask) {W : Set (List (Fin 4))}
    (hW : ∀ z ∈ W, Text p x z) (free : PrefixFree W) :
    Summable (fun z : W => weight R i z) ∧ ∑' z : W, weight R i z ≤ 1 := by
  have nonneg : ∀ z : W, 0 ≤ weight R i z := fun z => Survival.weight_nonneg R z i
  have bound : ∀ S : Finset W, ∑ z ∈ S, weight R i z ≤ 1 := by
    intro S
    have e : ∑ z ∈ S, weight R i z = ∑ z ∈ S.map (Function.Embedding.subtype _), weight R i z := by
      rw [Finset.sum_map]
      rfl
    have mem : ∀ z ∈ S.map (Function.Embedding.subtype _), z ∈ W := by
      intro z hz
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hz
      exact y.2
    rw [e]
    refine (weight_sum_le R ((S.map (Function.Embedding.subtype _)).sup List.length) p x i _
      (fun z hz => Finset.le_sup (f := List.length) hz) (fun z hz => hW z (mem z hz)) ?_).trans (room_le R p x)
    exact fun z hz z' hz' => free z (mem z hz) z' (mem z' hz')
  exact ⟨summable_of_sum_le nonneg bound, Real.tsum_le_of_sum_le nonneg bound⟩

/-- The definition of a text and its form by letters. -/
theorem text_of_textAt (z : List (Fin 4)) : ∀ (p : Fin 4) (x : List (Fin 2)), (p = 2 → z ≠ [] ∧ (z.head? = some 2 ∨
    z.head? = some 3)) → (z.head? = some 1 → p = 0 ∨ p = 1) → TextAt x z → Text p x z := by
  induction z with
  | nil =>
    intro p x hp _ h
    obtain ⟨y, hy, h⟩ := h.row
    refine ⟨fun e => (hp e).1 rfl, ?_⟩
    rcases h with rfl | ⟨y', rfl⟩
    · exact .inl (by simpa [rowOne] using hy)
    · exact .inr (by rw [hy]; rfl)
  | cons e z ih =>
    intro p x hp h1 h
    have rest : ∀ x', (∃ y, x' = rowOne z ++ y ∧ (y = [] ∨ ∃ y', y = 0 :: y')) → TextAt x' z := fun x' hx =>
      ⟨fun u a v hz => h.before_b (e :: u) a v (by rw [hz]; rfl),
        fun u v hz => h.after_c (e :: u) v (by rw [hz]; rfl), hx⟩
    have next2 : e = 2 → z ≠ [] ∧ (z.head? = some 2 ∨ z.head? = some 3) := by
      rintro rfl
      obtain ⟨a, v', rfl, ha⟩ := h.after_c [] z rfl
      exact ⟨by simp, by rcases ha with rfl | rfl <;> simp⟩
    have next1 : z.head? = some 1 → e = 0 ∨ e = 1 := by
      intro hz
      cases z with
      | nil => simp at hz
      | cons a z =>
        obtain rfl : a = 1 := by simpa using hz
        exact h.before_b [] e z rfl
    have go := fun x' hx => ih e x' next2 next1 (rest x' hx)
    obtain ⟨y, hy, hy'⟩ := h.row
    unfold Text
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · have hx : x = 0 :: (rowOne z ++ y) := by rw [hy]; rfl
      rw [ite_eq_left rfl, hx]
      refine ⟨fun e => ?_, rfl, go _ ⟨y, rfl, hy'⟩⟩
      have := (hp e).2
      simp at this
    · have hx : x = 1 :: (rowOne z ++ y) := by rw [hy]; rfl
      rw [ite_eq_right (by decide), ite_eq_left rfl, hx]
      have := h1 rfl
      refine ⟨?_, ?_, rfl, go _ ⟨y, rfl, hy'⟩⟩ <;> rintro rfl <;> simp at this
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      exact go x ⟨y, hy, hy'⟩
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      exact go x ⟨y, hy, hy'⟩

/-- **Formula `eq:kraft`.** Let 𝒲 be a set of texts at the row x, none of which is a beginning of another one. For
every state i the sum of the weights W_i(z) over 𝒲 converges and is at most one. -/
theorem eq_kraft (x : List (Fin 2)) (W : Set (List (Fin 4))) (texts : ∀ z ∈ W, TextAt x z)
    (free : ∀ z ∈ W, ∀ z' ∈ W, z <+: z' → z = z') (i : Mask) :
    Summable (fun z : W => weight R i z) ∧ ∑' z : W, weight R i z ≤ 1 :=
  weight_summable R 1 x i (fun z hz => text_of_textAt z 1 x (fun h => absurd h (by decide)) (fun _ => .inr rfl)
    (texts z hz)) free

end PaperUpper

/-- info: 'PaperUpper.eq_kraft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_kraft
