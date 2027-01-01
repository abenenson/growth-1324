module

public import Growth1324.Upper.Equations.Residuals
public import Tests.Paper.Upper.WordSums

@[expose] public section

/-! # One gap

The lemma on one gap with formula `eq:token`. -/

noncomputable section
open Growth1324.Upper Finset
open scoped Classical

namespace PaperUpper

variable (R : Reader)

/-! ## Words and their parts -/

theorem last_append (u v : List (Fin 4)) : ∀ i, last i (u ++ v) = last (last i u) v := by
  induction u with
  | nil => intro i; rfl
  | cons e u ih => intro i; exact ih _

/-- W_i(zz') = W_i(z) W_j(z'), where j is the state after z. -/
theorem weight_append (u v : List (Fin 4)) : ∀ i, weight R i (u ++ v) = weight R i u * weight R (last i u) v := by
  induction u with
  | nil => intro i; simp [weight, last]
  | cons e u ih =>
    intro i
    rw [List.cons_append]
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · simp [weight_a, ih, last, mul_assoc]
    · simp [weight_b, ih, last]
    · simp [weight_c, ih, last, mul_assoc]
    · simp [weight_d, ih, last, mul_assoc]

/-- A sum over all words with a condition is a sum over the words of the condition. -/
theorem hasSum_words {P Q : List (Fin 4) → Prop} {F : List (Fin 4) → ℝ} {a : ℝ}
    (h : HasSum (fun z => if P z then F z else 0) a) (e : ∀ z, Q z ↔ P z) : HasSum (fun z : {z // Q z} => F z) a := by
  have := (hasSum_subtype_iff_indicator (f := F) (s := {z | Q z}) (a := a)).2 (h.congr_fun fun z => by
    simp [Set.indicator_apply, e])
  exact this

/-! ## Gaps -/

/-- A gap is a word over c, d that is empty or ends with d. -/
def IsGap (G : List (Fin 4)) : Prop := (∀ e ∈ G, e = 2 ∨ e = 3) ∧ (G = [] ∨ G.getLast? = some 3)

/-- The second row never falls more than m below its first height. -/
def StaysAbove (m : ℕ) (G : List (Fin 4)) : Prop := ∀ v, v <+: G → -(m : ℤ) ≤ height (rowTwo v)

/-- The rest of a gap after the letter p, with the reserve M. -/
def GapFrom (p : Fin 4) (M : ℕ∞) (G : List (Fin 4)) : Prop :=
  (∀ e ∈ G, e = 2 ∨ e = 3) ∧ G.getLast?.getD p ≠ 2 ∧ ∀ v, v <+: G → (v.count 3 : ℕ∞) ≤ v.count 2 + M

theorem gapFrom_c (p : Fin 4) (M : ℕ∞) (G : List (Fin 4)) : GapFrom p M (2 :: G) ↔ GapFrom 2 (M + 1) G := by
  unfold GapFrom
  refine and_congr (by simp) (and_congr (by simp [List.getLast?_cons]) ⟨fun h v hv => ?_, fun h v hv => ?_⟩)
  · have := h (2 :: v) (List.prefix_cons_iff.2 (.inr ⟨v, rfl, hv⟩))
    simp only [List.count_cons, beq_iff_eq, Fin.reduceEq, ite_true, ite_false, add_zero] at this
    push_cast at this
    refine this.trans (le_of_eq ?_)
    ring
  · rcases List.prefix_cons_iff.1 hv with rfl | ⟨t, rfl, ht⟩
    · simp
    · simp only [List.count_cons, beq_iff_eq, Fin.reduceEq, ite_true, ite_false, add_zero]
      push_cast
      refine (h t ht).trans (le_of_eq ?_)
      ring

theorem gapFrom_d (p : Fin 4) (k : ℕ∞) (G : List (Fin 4)) : GapFrom p (k + 1) (3 :: G) ↔ GapFrom 3 k G := by
  unfold GapFrom
  refine and_congr (by simp) (and_congr (by simp [List.getLast?_cons]) ⟨fun h v hv => ?_, fun h v hv => ?_⟩)
  · have := h (3 :: v) (List.prefix_cons_iff.2 (.inr ⟨v, rfl, hv⟩))
    simp only [List.count_cons, beq_iff_eq, Fin.reduceEq, ite_true, ite_false, add_zero] at this
    push_cast at this
    rw [← add_assoc] at this
    exact (ENat.add_le_add_iff_right (by simp)).1 this
  · rcases List.prefix_cons_iff.1 hv with rfl | ⟨t, rfl, ht⟩
    · simp
    · simp only [List.count_cons, beq_iff_eq, Fin.reduceEq, ite_true, ite_false, add_zero]
      push_cast
      rw [← add_assoc]
      exact add_le_add_left (h t ht) 1

theorem gapFrom_d_zero (p : Fin 4) (G : List (Fin 4)) : ¬GapFrom p 0 (3 :: G) := by
  intro h
  have := h.2.2 [3] (List.prefix_cons_iff.2 (.inr ⟨[], rfl, List.nil_prefix⟩))
  simp at this

/-- The words in front of one opening sign are the gaps, each with the letter a after it. -/
theorem rest_gap (z : List (Fin 4)) : ∀ p M st, Rest False p [0] M st z ↔ ∃ G, z = G ++ [0] ∧ GapFrom p M G := by
  induction z with
  | nil => intro p M st; simp [Rest]
  | cons e z ih =>
    intro p M st
    have shape : (∃ G, e :: z = G ++ [0] ∧ GapFrom p M G) ↔
        (e = 0 ∧ z = [] ∧ p ≠ 2) ∨ ∃ G, z = G ++ [0] ∧ GapFrom p M (e :: G) := by
      constructor
      · rintro ⟨G, hG, h⟩
        cases G with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hG
          exact .inl ⟨hG.1, hG.2, by simpa using h.2.1⟩
        | cons a G =>
          simp only [List.cons_append, List.cons.injEq] at hG
          exact .inr ⟨G, hG.2, by rw [hG.1]; exact h⟩
      · rintro (⟨rfl, rfl, hp⟩ | ⟨G, rfl, h⟩)
        · refine ⟨[], rfl, by simp, by simpa using hp, fun v hv => ?_⟩
          rw [List.prefix_nil.1 hv]
          simp
        · exact ⟨e :: G, rfl, h⟩
    rw [shape]
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · have no : ¬∃ G, z = G ++ [0] ∧ GapFrom p M (0 :: G) := by
        rintro ⟨G, _, h⟩
        simpa using h.1 0 (by simp)
      rw [rest_a]
      constructor
      · rintro ⟨hp, _, h⟩
        exact .inl ⟨rfl, (rest_empty (fun h => h) z _ _ _ h).1, hp⟩
      · rintro (⟨_, rfl, hp⟩ | h)
        · exact ⟨hp, rfl, by simp [Rest]⟩
        · exact absurd h no
    · have no : ¬∃ G, z = G ++ [0] ∧ GapFrom p M (1 :: G) := by
        rintro ⟨G, _, h⟩
        simpa using h.1 1 (by simp)
      constructor
      · intro h
        cases st <;> simp [rest_b_nil, rest_b_cons] at h
      · rintro (⟨h, _⟩ | h)
        · simp at h
        · exact absurd h no
    · rw [rest_c, ih]
      simp only [gapFrom_c]
      simp
    · rcases Survival.enat_cases M with rfl | ⟨k, rfl⟩
      · simp [rest_d_zero, gapFrom_d_zero]
      · rw [rest_d_succ, ih]
        simp only [gapFrom_d]
        simp

theorem gapFrom_iff (M : ℕ∞) (G : List (Fin 4)) :
    GapFrom 1 M G ↔ IsGap G ∧ ∀ v, v <+: G → (v.count 3 : ℕ∞) ≤ v.count 2 + M := by
  unfold GapFrom IsGap
  rw [← and_assoc]
  refine and_congr_left fun _ => and_congr_right fun h => ?_
  rcases List.eq_nil_or_concat G with rfl | ⟨u, e, rfl⟩
  · simp
  · have he := h e (by simp)
    rcases he with rfl | rfl <;> simp

theorem staysAbove_iff (m : ℕ) (G : List (Fin 4)) :
    StaysAbove m G ↔ ∀ v, v <+: G → (v.count 3 : ℕ∞) ≤ v.count 2 + (m : ℕ∞) := by
  refine forall_congr' fun v => imp_congr_right fun _ => ?_
  rw [height, (count_rowTwo v).1, (count_rowTwo v).2]
  constructor
  · intro h
    exact_mod_cast (show v.count 3 ≤ v.count 2 + m by omega)
  · intro h
    have : v.count 3 ≤ v.count 2 + m := by exact_mod_cast h
    omega

/-- The sum over the gaps with the reserve M. -/
theorem hasSum_gaps (f : Mask → ℝ) (M : ℕ∞) (i : Mask) {Q : List (Fin 4) → Prop} (hQ : ∀ G, Q G ↔ GapFrom 1 M G) :
    HasSum (fun G : {G // Q G} => R.α * weight R i G * f (last i G)) (Survival.gapVal R (fun _ => f) M i) := by
  have h := hasSum_rest False R f 1 (by decide) (by decide) [0] M [] i
  have e : Survival.run R [0] (endValue False R f) M [] i = Survival.gapVal R (fun _ => f) M i := by
    rw [Survival.run_open, Survival.run_nil]
    unfold Survival.push endValue
    simp
  rw [e] at h
  let g : {G // Q G} → List (Fin 4) := fun G => G.1 ++ [0]
  have inj : Function.Injective g := fun a b h => Subtype.ext (List.append_cancel_right h)
  have h' := (inj.hasSum_iff (f := fun z => if Rest False 1 [0] M [] z then term R f i z else 0) (a := _) fun z hz => by
    refine ite_eq_right fun hr => hz ?_
    obtain ⟨G, rfl, hG⟩ := (rest_gap z _ _ _).1 hr
    exact ⟨⟨G, (hQ G).2 hG⟩, rfl⟩).2 h
  refine h'.congr_fun fun G => ?_
  have hr : Rest False 1 [0] M [] (G.1 ++ [0]) := (rest_gap _ _ _ _).2 ⟨G.1, rfl, (hQ G.1).1 G.2⟩
  simp only [Function.comp, g]
  have e1 : weight R (last i G.1) [0] = R.α := by simp [weight]
  have e2 : last (last i G.1) [0] = last i G.1 := by simp [last]
  rw [ite_eq_left hr, term, weight_append, last_append, e1, e2]
  ring

/-! ## The lemma -/

/-- H f for the empty forest, applied j times. -/
abbrev descend (j : ℕ) (f : Mask → ℝ) : Mask → ℝ := (drop R .nil)^[j] f

/-- **Lemma (One gap), part (i).** (Γf)(i) is the sum of α W_i(G) f(j) over all gaps G, where j is the state after G.
The series converges absolutely. We have Γf = αf + s Tf, where Tf is the only solution of `eq:token`. In particular
Γ1 = 1. -/
theorem lemma_gap_i (f : Mask → ℝ) :
    (∀ i, Summable fun G : {G // IsGap G} => |R.α * weight R i G * f (stateAfterWord i G)|) ∧
    (∀ i, HasSum (fun G : {G // IsGap G} => R.α * weight R i G * f (stateAfterWord i G)) (gap R f i)) ∧
    (∀ i, gap R f i = R.α * f i + R.s * token R f i) ∧
    (∀ T : Mask → ℝ, (∀ i, T i = R.q i * T (up i) + (1 - R.q i) * (R.α * f (down i) + R.s * T (down i))) ↔
      T = token R f) ∧
    gap R (fun _ => 1) = fun _ => 1 := by
  have main : ∀ i, HasSum (fun G : {G // IsGap G} => R.α * weight R i G * f (stateAfterWord i G)) (gap R f i) := by
    intro i
    have h := hasSum_gaps R f ⊤ i (Q := IsGap) fun G => by rw [gapFrom_iff]; simp
    rw [← congrFun ((Survival.equations R).gap_eq f) i] at h
    simpa only [last_eq] using h
  refine ⟨fun i => (main i).summable.abs, main, fun i => rfl, fun T => ⟨fun h => eq_token R h, ?_⟩, ?_⟩
  · rintro rfl
    exact token_eq R f
  · have one : (fun _ => 1 : Mask → ℝ) = token R fun _ => 1 := eq_token R fun i => by
      simp only [Reader.α]
      ring
    funext i
    rw [gap, ← one, Reader.α]
    ring

/-- **Lemma (One gap), part (ii).** The sum over the gaps in which the second row never falls more than m below its
first height is ((1 - H^(m+1)) Γf)(i). -/
theorem lemma_gap_ii (f : Mask → ℝ) (m : ℕ) (i : Mask) :
    HasSum (fun G : {G // IsGap G ∧ StaysAbove m G} => R.α * weight R i G * f (stateAfterWord i G))
      (gap R f i - descend R (m + 1) (gap R f) i) := by
  have h := hasSum_gaps R f m i (Q := fun G => IsGap G ∧ StaysAbove m G) fun G => by
    rw [gapFrom_iff, staysAbove_iff]
  rw [Survival.gapVal_reserve, ← (Survival.equations R).gap_eq f,
    ← congrFun (Survival.iterate_total (Survival.descentEqs R) (gap R f) m) i] at h
  simp only [last_eq] at h
  exact h

/-- **Lemma (One gap), part (iii).** For j ≥ 9 there is a number θ with 0 ≤ θ ≤ 1 and H^j f = θ H^9 f for all
functions f. -/
theorem lemma_gap_iii (j : ℕ) (hj : 9 ≤ j) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ (f : Mask → ℝ) i, descend R j f i = θ * descend R 9 f i := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨θ, h0, h1, h⟩ := Survival.fallVal_large (Survival.descentEqs R) l
  refine ⟨θ, h0, h1, fun f i => ?_⟩
  have e1 := congrFun (Survival.iterate_total (Survival.descentEqs R) f (8 + l)) i
  have e2 := congrFun (Survival.iterate_total (Survival.descentEqs R) f 8) i
  rw [show 9 + l = 8 + l + 1 by omega]
  exact e1.trans ((h f i).trans (congrArg _ e2.symm))

end PaperUpper

/-- info: 'PaperUpper.lemma_gap_i' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.lemma_gap_i

/-- info: 'PaperUpper.lemma_gap_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.lemma_gap_ii

/-- info: 'PaperUpper.lemma_gap_iii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.lemma_gap_iii
