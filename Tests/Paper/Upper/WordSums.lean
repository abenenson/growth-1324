module

public import Growth1324.Upper.Survival.Step
public import Tests.Paper.Upper.TotalWeight

@[expose] public section

/-! # Sums over words and the values of the library

The library computes the values of the reader by linear equations, reserve by reserve. Here the same values are sums
over words. A word is read letter by letter. The first letter gives the equations, `eq:kraft` gives convergence, and
the equations have only one bounded solution.

Two kinds of words occur. Those of the first kind end with a letter of the first row, or they are empty. Those of the
second kind end with the letter d at which the second row first falls through all reserves. -/

noncomputable section
open Growth1324.Upper Finset
open Growth1324.Upper.Survival (StackVal SBdd Val Bdd pop push run gapVal tokenVal fallVal enc read)
open scoped Classical

namespace PaperUpper

/-! ## The words -/

/-- The rest z of a word, if p is the letter before it, x the rest of the row, m the reserve of the last pending a and
st the reserves of the older ones, each counted from the next one. `falls` says which kind of word it is. -/
def Rest (falls : Prop) : Fin 4 → List (Fin 2) → ℕ∞ → List ℕ∞ → List (Fin 4) → Prop
  | p, x, _, _, [] => ¬falls ∧ p ≠ 2 ∧ p ≠ 3 ∧ x = []
  | p, x, m, st, e :: z =>
    if e = 0 then p ≠ 2 ∧ x.head? = some 0 ∧ Rest falls 0 x.tail 0 (m :: st) z
    else if e = 1 then p ≠ 2 ∧ p ≠ 3 ∧ x.head? = some 1 ∧
      match st with
      | [] => Rest falls 1 x.tail m [] z
      | n :: st' => Rest falls 1 x.tail (m + n) st' z
    else if e = 2 then Rest falls 2 x (m + 1) st z
    else if m = 0 then falls ∧ x = [] ∧ st = [] ∧ z = []
    else Rest falls 3 x (m - 1) st z

variable {falls : Prop}

theorem rest_a (p x m st) (z : List (Fin 4)) : Rest falls p x m st (0 :: z) ↔
    p ≠ 2 ∧ x.head? = some 0 ∧ Rest falls 0 x.tail 0 (m :: st) z := by simp [Rest]

theorem rest_b_nil (p x m) (z : List (Fin 4)) : Rest falls p x m [] (1 :: z) ↔
    p ≠ 2 ∧ p ≠ 3 ∧ x.head? = some 1 ∧ Rest falls 1 x.tail m [] z := by simp [Rest]

theorem rest_b_cons (p x m n st) (z : List (Fin 4)) : Rest falls p x m (n :: st) (1 :: z) ↔
    p ≠ 2 ∧ p ≠ 3 ∧ x.head? = some 1 ∧ Rest falls 1 x.tail (m + n) st z := by simp [Rest]

theorem rest_c (p x m st) (z : List (Fin 4)) : Rest falls p x m st (2 :: z) ↔ Rest falls 2 x (m + 1) st z := by
  simp [Rest]

theorem rest_d_zero (p x st) (z : List (Fin 4)) : Rest falls p x 0 st (3 :: z) ↔ falls ∧ x = [] ∧ st = [] ∧ z = [] := by
  simp [Rest]

theorem rest_d_succ (p x k st) (z : List (Fin 4)) : Rest falls p x (k + 1) st (3 :: z) ↔ Rest falls 3 x k st z := by
  simp [Rest]

/-- Words of the first kind with nothing left of the row are empty. -/
theorem rest_empty (hf : ¬falls) (z : List (Fin 4)) : ∀ p m st, Rest falls p [] m st z → z = [] ∧ p ≠ 2 ∧ p ≠ 3 := by
  induction z with
  | nil => intro p m st h; exact ⟨rfl, h.2.1, h.2.2.1⟩
  | cons e z ih =>
    intro p m st h
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · simp [rest_a] at h
    · cases st <;> simp [rest_b_nil, rest_b_cons] at h
    · exact absurd rfl (ih _ _ _ ((rest_c _ _ _ _ _).1 h)).2.1
    · rcases Survival.enat_cases m with rfl | ⟨k, rfl⟩
      · exact absurd ((rest_d_zero _ _ _ _).1 h).1 hf
      · exact absurd rfl (ih _ _ _ ((rest_d_succ _ _ _ _ _).1 h)).2.2

theorem rest_stack (hf : falls) (z : List (Fin 4)) : ∀ p m n st, ¬Rest falls p [] m (n :: st) z := by
  induction z with
  | nil => intro p m n st h; exact h.1 hf
  | cons e z ih =>
    intro p m n st h
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · simp [rest_a] at h
    · simp [rest_b_cons] at h
    · exact ih _ _ _ _ ((rest_c _ _ _ _ _).1 h)
    · rcases Survival.enat_cases m with rfl | ⟨k, rfl⟩
      · simpa using ((rest_d_zero _ _ _ _).1 h).2.2.1
      · exact ih _ _ _ _ ((rest_d_succ _ _ _ _ _).1 h)

theorem rest_text (z : List (Fin 4)) : ∀ p x m st, Rest falls p x m st z → Text p x z := by
  induction z with
  | nil => intro p x m st h; exact ⟨h.2.1, .inl h.2.2.2⟩
  | cons e z ih =>
    intro p x m st h
    unfold Text
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · rw [ite_eq_left rfl]
      rw [rest_a] at h
      exact ⟨h.1, h.2.1, ih _ _ _ _ h.2.2⟩
    · rw [ite_eq_right (by decide), ite_eq_left rfl]
      cases st with
      | nil => rw [rest_b_nil] at h; exact ⟨h.1, h.2.1, h.2.2.1, ih _ _ _ _ h.2.2.2⟩
      | cons n st => rw [rest_b_cons] at h; exact ⟨h.1, h.2.1, h.2.2.1, ih _ _ _ _ h.2.2.2⟩
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      exact ih _ _ _ _ ((rest_c _ _ _ _ _).1 h)
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      rcases Survival.enat_cases m with rfl | ⟨k, rfl⟩
      · obtain ⟨_, rfl, _, rfl⟩ := (rest_d_zero _ _ _ _).1 h
        exact ⟨by decide, .inl rfl⟩
      · exact ih _ _ _ _ ((rest_d_succ _ _ _ _ _).1 h)

theorem rest_free (z : List (Fin 4)) : ∀ p x m st z', Rest falls p x m st z → Rest falls p x m st z' → z <+: z' →
    z = z' := by
  induction z with
  | nil =>
    intro p x m st z' h h' _
    obtain rfl : x = [] := h.2.2.2
    exact (rest_empty h.1 z' _ _ _ h').1.symm
  | cons e z ih =>
    intro p x m st z' h h' hz
    obtain ⟨t, rfl⟩ := hz
    rw [List.cons_append] at h' ⊢
    congr 1
    have hp : z <+: z ++ t := List.prefix_append z t
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · rw [rest_a] at h h'
      exact ih _ _ _ _ _ h.2.2 h'.2.2 hp
    · cases st with
      | nil => rw [rest_b_nil] at h h'; exact ih _ _ _ _ _ h.2.2.2 h'.2.2.2 hp
      | cons n st => rw [rest_b_cons] at h h'; exact ih _ _ _ _ _ h.2.2.2 h'.2.2.2 hp
    · rw [rest_c] at h h'
      exact ih _ _ _ _ _ h h' hp
    · rcases Survival.enat_cases m with rfl | ⟨k, rfl⟩
      · rw [rest_d_zero] at h h'
        rw [h'.2.2.2, h.2.2.2]
      · rw [rest_d_succ] at h h'
        exact ih _ _ _ _ _ h h' hp

/-! ## The sums -/

variable (R : Reader)

/-- The state of the second row after a word. -/
def last : Mask → List (Fin 4) → Mask
  | i, [] => i
  | i, e :: z => last (if e = 2 then up i else if e = 3 then down i else i) z

theorem last_eq (z : List (Fin 4)) : ∀ i, last i z = Entropy.run i (rowTwo z) := by
  induction z with
  | nil => intro i; rfl
  | cons e z ih =>
    intro i
    rw [last, ih]
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl <;> simp [rowTwo, Entropy.rowTwo, Entropy.run]

/-- The state after a word, if it was i before it: the state that is reached when the second row is read. -/
abbrev stateAfterWord (i : Mask) (z : List (Fin 4)) : Mask := Entropy.run i (rowTwo z)

/-- The weight of a word times the value of f at the state after it. -/
def term (f : Mask → ℝ) (i : Mask) (z : List (Fin 4)) : ℝ := weight R i z * f (last i z)

theorem term_nil (f : Mask → ℝ) (i : Mask) : term R f i [] = f i := by simp [term, weight, last]
theorem term_a (f : Mask → ℝ) (i : Mask) (z) : term R f i (0 :: z) = R.α * term R f i z := by
  simp [term, weight, last, mul_assoc]
theorem term_b (f : Mask → ℝ) (i : Mask) (z) : term R f i (1 :: z) = term R f i z := by simp [term, weight, last]
theorem term_c (f : Mask → ℝ) (i : Mask) (z) : term R f i (2 :: z) = R.q i * term R f (up i) z := by
  simp [term, weight, last, mul_assoc]
theorem term_d (f : Mask → ℝ) (i : Mask) (z) : term R f i (3 :: z) = R.s * (1 - R.q i) * term R f (down i) z := by
  simp [term, weight, last, mul_assoc]

/-- The sum over the words that satisfy P. -/
def wordSum (P : List (Fin 4) → Prop) (f : Mask → ℝ) (i : Mask) : ℝ := ∑' z, if P z then term R f i z else 0

/-- Convergence of the sums over texts without beginnings in the set. -/
theorem wordSum_bound {P : List (Fin 4) → Prop} {p : Fin 4} {x : List (Fin 2)} (hP : ∀ z, P z → Text p x z)
    (free : ∀ z z', P z → P z' → z <+: z' → z = z') {f : Mask → ℝ} {C : ℝ} (hC : ∀ i, |f i| ≤ C) (i : Mask) :
    Summable (fun z => if P z then term R f i z else 0) ∧ |wordSum R P f i| ≤ C := by
  obtain ⟨hs, ht⟩ := weight_summable R p x i (W := {z | P z}) hP fun z hz z' hz' => free z z' hz hz'
  have hs' : Summable fun z => if P z then weight R i z else 0 := by
    refine (summable_subtype_iff_indicator.1 hs).congr fun z => ?_
    simp [Set.indicator_apply]
  have ht' : ∑' z, (if P z then weight R i z else 0) ≤ 1 := by
    refine le_trans (le_of_eq ?_) ht
    rw [tsum_subtype {z | P z} fun z => weight R i z]
    exact tsum_congr fun z => by simp [Set.indicator_apply]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have le : ∀ z, ‖if P z then term R f i z else 0‖ ≤ (if P z then weight R i z else 0) * C := by
    intro z
    split_ifs
    · rw [term, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Survival.weight_nonneg R z i)]
      exact mul_le_mul_of_nonneg_left (hC _) (Survival.weight_nonneg R z i)
    · simp
  refine ⟨Summable.of_norm_bounded (hs'.mul_right C) le, ?_⟩
  rw [← Real.norm_eq_abs, wordSum]
  refine (tsum_of_norm_bounded (hs'.mul_right C).hasSum le).trans ?_
  rw [tsum_mul_right]
  exact mul_le_of_le_one_left hC0 ht'

/-- A word is empty or has a first letter. -/
def lettersEquiv : Unit ⊕ (Fin 4 × List (Fin 4)) ≃ List (Fin 4) where
  toFun := Sum.elim (fun _ => []) fun x => x.1 :: x.2
  invFun
    | [] => .inl ()
    | e :: z => .inr (e, z)
  left_inv := by rintro (_ | ⟨e, z⟩) <;> rfl
  right_inv := by rintro (_ | ⟨e, z⟩) <;> rfl

theorem tsum_letters {F : List (Fin 4) → ℝ} (h : Summable F) :
    ∑' z, F z = F [] + ∑ e : Fin 4, ∑' z, F (e :: z) := by
  have h' : Summable (F ∘ lettersEquiv) := lettersEquiv.summable_iff.2 h
  have hr : Summable fun x : Fin 4 × List (Fin 4) => F (x.1 :: x.2) := h'.comp_injective Sum.inr_injective
  have hl : Summable fun _ : Unit => F [] := h'.comp_injective Sum.inl_injective
  rw [← lettersEquiv.tsum_eq F, Summable.tsum_sum hl hr]
  congr 1
  · simp [lettersEquiv]
  · change ∑' x : Fin 4 × List (Fin 4), F (x.1 :: x.2) = _
    rw [hr.tsum_prod, tsum_fintype]

variable (falls)

/-- The sum over the words `Rest`. -/
def restSum (f : Mask → ℝ) (p : Fin 4) (x : List (Fin 2)) : StackVal :=
  fun m st i => wordSum R (Rest falls p x m st) f i

variable {f : Mask → ℝ}

theorem restSum_bound {C : ℝ} (hC : ∀ i, |f i| ≤ C) (p x m st i) :
    Summable (fun z => if Rest falls p x m st z then term R f i z else 0) ∧ |restSum falls R f p x m st i| ≤ C :=
  wordSum_bound R (fun z => rest_text z p x m st) (fun z z' => rest_free z p x m st z') hC i

theorem exists_bound (f : Mask → ℝ) : ∃ C, ∀ i, |f i| ≤ C := by
  obtain ⟨C, hC⟩ := Survival.bdd_mask f
  exact ⟨C, hC 0⟩

theorem restSum_letters (f : Mask → ℝ) (p x m st i) : restSum falls R f p x m st i =
    (if Rest falls p x m st [] then f i else 0) +
      ((∑' z, if Rest falls p x m st (0 :: z) then term R f i (0 :: z) else 0)
      + (∑' z, if Rest falls p x m st (1 :: z) then term R f i (1 :: z) else 0)
      + (∑' z, if Rest falls p x m st (2 :: z) then term R f i (2 :: z) else 0)
      + ∑' z, if Rest falls p x m st (3 :: z) then term R f i (3 :: z) else 0) := by
  obtain ⟨C, hC⟩ := exists_bound f
  rw [restSum, wordSum, tsum_letters (restSum_bound falls R hC p x m st i).1, Fin.sum_univ_four, term_nil]

theorem tsum_part {P Q : List (Fin 4) → Prop} {c : Prop} [Decidable c] {g h : List (Fin 4) → ℝ} {a : ℝ}
    (hP : ∀ z, P z ↔ c ∧ Q z) (hg : ∀ z, g z = a * h z) :
    (∑' z, if P z then g z else 0) = if c then a * ∑' z, (if Q z then h z else 0) else 0 := by
  by_cases hc : c
  · rw [ite_eq_left hc, ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    by_cases hQ : Q z <;> simp [hP, hc, hQ, hg]
  · rw [ite_eq_right hc]
    simp [hP, hc]

theorem part_a (f : Mask → ℝ) (p x m st i) :
    (∑' z, if Rest falls p x m st (0 :: z) then term R f i (0 :: z) else 0) =
      if p ≠ 2 ∧ x.head? = some 0 then R.α * restSum falls R f 0 x.tail 0 (m :: st) i else 0 :=
  tsum_part (fun z => (rest_a (falls := falls) p x m st z).trans and_assoc.symm) fun z => term_a R f i z

theorem part_b (f : Mask → ℝ) (p x m st i) :
    (∑' z, if Rest falls p x m st (1 :: z) then term R f i (1 :: z) else 0) =
      if p ≠ 2 ∧ p ≠ 3 ∧ x.head? = some 1 then pop (restSum falls R f 1 x.tail) m st i else 0 := by
  cases st with
  | nil =>
    have := tsum_part (a := 1) (g := fun z => term R f i (1 :: z)) (h := term R f i)
      (c := p ≠ 2 ∧ p ≠ 3 ∧ x.head? = some 1) (fun z => (rest_b_nil (falls := falls) p x m z).trans (by tauto))
      fun z => by rw [term_b, one_mul]
    rw [one_mul] at this
    exact this
  | cons n st =>
    have := tsum_part (a := 1) (g := fun z => term R f i (1 :: z)) (h := term R f i)
      (c := p ≠ 2 ∧ p ≠ 3 ∧ x.head? = some 1) (fun z => (rest_b_cons (falls := falls) p x m n st z).trans (by tauto))
      fun z => by rw [term_b, one_mul]
    rw [one_mul] at this
    exact this

theorem part_c (f : Mask → ℝ) (p x m st i) :
    (∑' z, if Rest falls p x m st (2 :: z) then term R f i (2 :: z) else 0) =
      R.q i * restSum falls R f 2 x (m + 1) st (up i) := by
  have := tsum_part (c := True) (fun z => (rest_c (falls := falls) p x m st z).trans (true_and _).symm.to_iff)
    fun z => term_c R f i z
  rwa [ite_eq_left trivial] at this

theorem part_d_succ (f : Mask → ℝ) (p x k st i) :
    (∑' z, if Rest falls p x (k + 1) st (3 :: z) then term R f i (3 :: z) else 0) =
      R.s * (1 - R.q i) * restSum falls R f 3 x k st (down i) := by
  have := tsum_part (c := True) (fun z => (rest_d_succ (falls := falls) p x k st z).trans (true_and _).symm.to_iff)
    fun z => term_d R f i z
  rwa [ite_eq_left trivial] at this

theorem part_d_zero (f : Mask → ℝ) (p x st i) :
    (∑' z, if Rest falls p x 0 st (3 :: z) then term R f i (3 :: z) else 0) =
      if falls ∧ x = [] ∧ st = [] then R.s * (1 - R.q i) * f (down i) else 0 := by
  have := tsum_part (c := falls ∧ x = [] ∧ st = []) (Q := fun z => z = [])
    (fun z => (rest_d_zero (falls := falls) p x st z).trans (by tauto)) fun z => term_d R f i z
  rw [this]
  congr 2
  exact (tsum_eq_single [] fun z hz => ite_eq_right hz).trans ((ite_eq_left rfl).trans (term_nil R f _))

/-! ## The equations and their solution -/

theorem bdd_open (f : Mask → ℝ) (x : List (Fin 2)) (st : List ℕ∞) :
    Bdd fun m' j => restSum falls R f 0 x 0 (m' :: st) j := by
  obtain ⟨C, hC⟩ := exists_bound f
  exact ⟨C, fun m i => (restSum_bound falls R hC 0 x 0 (m :: st) i).2⟩

theorem restSum_open (f : Mask → ℝ) (p : Fin 4) (hp : p ≠ 2) (x m st i) : restSum falls R f p (0 :: x) m st i =
    R.α * restSum falls R f 0 x 0 (m :: st) i + restSum falls R f 2 (0 :: x) m st i := by
  rw [restSum_letters, restSum_letters falls R f 2, part_a, part_a, part_b, part_b, part_c, part_c]
  rcases Survival.enat_cases m with rfl | ⟨k, rfl⟩
  · rw [part_d_zero, part_d_zero]
    simp [Rest, hp]
  · rw [part_d_succ, part_d_succ]
    simp [Rest, hp]
    ring

/-- In front of an opening sign, with p = c, the sum runs over the gaps that are not empty. -/
theorem restSum_token (f : Mask → ℝ) (x m st i) : restSum falls R f 2 (0 :: x) m st i =
    R.s * tokenVal R (fun m' j => restSum falls R f 0 x 0 (m' :: st) j) m i := by
  have hb := bdd_open falls R f x st
  set Φ : Val := fun m' j => restSum falls R f 0 x 0 (m' :: st) j with hΦ
  have bX : Bdd fun m i => restSum falls R f 2 (0 :: x) m st i := by
    obtain ⟨C, hC⟩ := exists_bound f
    exact ⟨C, fun m i => (restSum_bound falls R hC 2 (0 :: x) m st i).2⟩
  have key : (fun m i => restSum falls R f 2 (0 :: x) m st i) = Survival.sol R (R.s • Survival.stopVal R Φ) := by
    refine Survival.sol_unique R ((hb.stopVal R).smul _) bX ?_
    funext m i
    rw [Pi.add_apply, Pi.add_apply, restSum_letters, part_a, part_b, part_c]
    rcases Survival.enat_cases m with rfl | ⟨k, rfl⟩
    · rw [part_d_zero, Survival.lin_zero]
      simp [Rest, Survival.stopVal_zero]
    · rw [part_d_succ, Survival.lin_succ, restSum_open falls R f 3 (by decide)]
      simp only [Pi.smul_apply, smul_eq_mul, Survival.stopVal_succ, hΦ]
      simp [Rest]
      ring
  have := congrFun (congrFun key m) i
  rw [Survival.sol_smul R (hb.stopVal R)] at this
  exact this

theorem restSum_gap (f : Mask → ℝ) (p : Fin 4) (hp : p ≠ 2) (x m st i) : restSum falls R f p (0 :: x) m st i =
    gapVal R (fun m' j => restSum falls R f 0 x 0 (m' :: st) j) m i := by
  rw [restSum_open falls R f p hp, restSum_token]
  rfl

theorem restSum_close (f : Mask → ℝ) (p : Fin 4) (hp : p ≠ 2) (hp' : p ≠ 3) (x m st i) :
    restSum falls R f p (1 :: x) m st i = pop (restSum falls R f 1 x) m st i := by
  have zero : ∀ p, p = 2 ∨ p = 3 → ∀ z m st, ¬Rest falls p (1 :: x) m st z := by
    intro p hp z
    induction z generalizing p with
    | nil => rintro m st ⟨_, _, _, h⟩; simp at h
    | cons e z ih =>
      intro m st h
      rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
      · simp [rest_a] at h
      · cases st with
        | nil => rw [rest_b_nil] at h; rcases hp with rfl | rfl <;> simp at h
        | cons n st => rw [rest_b_cons] at h; rcases hp with rfl | rfl <;> simp at h
      · exact ih 2 (.inl rfl) _ _ ((rest_c _ _ _ _ _).1 h)
      · rcases Survival.enat_cases m with rfl | ⟨k, rfl⟩
        · simp [rest_d_zero] at h
        · exact ih 3 (.inr rfl) _ _ ((rest_d_succ _ _ _ _ _).1 h)
  have z2 : ∀ m st i, restSum falls R f 2 (1 :: x) m st i = 0 := fun m st i => by
    simp [restSum, wordSum, zero 2 (.inl rfl)]
  have z3 : ∀ m st i, restSum falls R f 3 (1 :: x) m st i = 0 := fun m st i => by
    simp [restSum, wordSum, zero 3 (.inr rfl)]
  rw [restSum_letters, part_a, part_b, part_c, z2]
  rcases Survival.enat_cases m with rfl | ⟨k, rfl⟩
  · rw [part_d_zero]
    simp [Rest, hp, hp']
  · rw [part_d_succ, z3]
    simp [Rest, hp, hp']

/-- The value with nothing left of the row: f itself, or its value after the fall through the reserve. -/
def endValue (f : Mask → ℝ) : StackVal := fun m st i => if falls then (if st = [] then fallVal R f m i else 0) else f i

theorem sbdd_endValue (f : Mask → ℝ) : SBdd (endValue falls R f) := by
  obtain ⟨C, hC, h⟩ := (Survival.bdd_mask f).nonneg
  obtain ⟨E, hE, h'⟩ := (Survival.bdd_fallVal R f).nonneg
  refine ⟨C + E, fun m st i => ?_⟩
  have := h 0 i
  have := h' m i
  unfold endValue
  split_ifs
  · linarith
  · rw [abs_zero]; positivity
  · linarith

theorem restSum_end (f : Mask → ℝ) (p : Fin 4) (hp : falls ∨ p ≠ 2 ∧ p ≠ 3) (m st i) :
    restSum falls R f p [] m st i = endValue falls R f m st i := by
  by_cases hf : falls
  · rw [endValue, ite_eq_left hf]
    split_ifs with hst
    · subst hst
      have bX : Bdd fun m i => restSum falls R f 2 [] m [] i := by
        obtain ⟨C, hC⟩ := exists_bound f
        exact ⟨C, fun m i => (restSum_bound falls R hC 2 [] m [] i).2⟩
      have same : ∀ p m i, restSum falls R f p [] m [] i = restSum falls R f 2 [] m [] i := by
        intro p m i
        rw [restSum_letters, restSum_letters falls R f 2, part_a, part_a, part_b, part_b, part_c, part_c]
        rcases Survival.enat_cases m with rfl | ⟨k, rfl⟩
        · rw [part_d_zero, part_d_zero]
          simp [Rest, hf]
        · rw [part_d_succ, part_d_succ]
          simp [Rest, hf]
      rw [same]
      have key : (fun m i => restSum falls R f 2 [] m [] i) = Survival.sol R (Survival.endVal R f) := by
        refine Survival.sol_unique R (Survival.bdd_endVal R f) bX ?_
        funext m i
        rw [Pi.add_apply, Pi.add_apply, restSum_letters, part_a, part_b, part_c]
        rcases Survival.enat_cases m with rfl | ⟨k, rfl⟩
        · rw [part_d_zero, Survival.lin_zero, Survival.endVal_zero]
          simp [Rest, hf]
          ring
        · rw [part_d_succ, Survival.lin_succ, Survival.endVal_succ, same 3]
          simp [Rest, hf]
          ring
      exact congrFun (congrFun key m) i
    · obtain ⟨n, st, rfl⟩ := List.exists_cons_of_ne_nil hst
      simp [restSum, wordSum, rest_stack hf]
  · have hp := hp.resolve_left hf
    rw [endValue, ite_eq_right hf, restSum, wordSum]
    have : ∀ z, (if Rest falls p [] m st z then term R f i z else 0) = if z = [] then term R f i z else 0 := by
      intro z
      by_cases hz : z = []
      · subst hz
        simp [Rest, hf, hp]
      · rw [ite_eq_right hz, ite_eq_right fun h => hz (rest_empty hf z p m st h).1]
    rw [tsum_congr this, tsum_ite_eq, term_nil]

/-- **The sum over words is the value of the library.** -/
theorem restSum_eq_run (f : Mask → ℝ) (x : List (Fin 2)) : ∀ (p : Fin 4), p ≠ 2 → p ≠ 3 → ∀ m st i,
    restSum falls R f p x m st i = run R x (endValue falls R f) m st i := by
  induction x with
  | nil => intro p hp hp' m st i; exact restSum_end falls R f p (.inr ⟨hp, hp'⟩) m st i
  | cons e x ih =>
    intro p hp hp' m st i
    rcases Survival.fin2_cases e with rfl | rfl
    · rw [restSum_gap falls R f p hp, Survival.run_open]
      simp only [ih 0 (by decide) (by decide)]
      rfl
    · rw [restSum_close falls R f p hp hp', Survival.run_close]
      have : restSum falls R f 1 x = run R x (endValue falls R f) := by
        funext m st i
        exact ih 1 (by decide) (by decide) m st i
      rw [this]

theorem hasSum_rest (f : Mask → ℝ) (p : Fin 4) (hp : p ≠ 2) (hp' : p ≠ 3) (x m st i) :
    HasSum (fun z => if Rest falls p x m st z then term R f i z else 0) (run R x (endValue falls R f) m st i) := by
  obtain ⟨C, hC⟩ := exists_bound f
  rw [← restSum_eq_run falls R f x p hp hp']
  exact (restSum_bound falls R hC p x m st i).1.hasSum

/-- The row of a forest. -/
theorem run_forest (F : Domino.Forest) (K : StackVal) (m st i) :
    run R (enc F) K m st i = read R F (fun n => K n st) m i := by
  have := Survival.run_enc_aux R F [] enc rfl (fun _ _ => rfl) K m st i
  rwa [List.append_nil] at this

/-! ## The rows of forests -/

theorem prefix_enc (F : Domino.Forest) : ∀ v, v <+: enc F → v.count 1 ≤ v.count 0 := by
  have bal : ∀ G : Domino.Forest, (enc G).count 1 = (enc G).count 0 := by
    intro G
    induction G with
    | nil => rfl
    | node c f ic ih => simp [enc, ic, ih]; omega
  induction F with
  | nil => intro v hv; rw [List.prefix_nil.1 hv]; simp
  | node c f ic ih =>
    intro v hv
    rcases List.prefix_cons_iff.1 hv with rfl | ⟨t, rfl, ht⟩
    · simp
    rcases List.prefix_or_prefix_of_prefix ht (List.prefix_append (enc c) (1 :: enc f)) with h | ⟨r, rfl⟩
    · have := ic t h
      simp
      omega
    · rcases List.prefix_cons_iff.1 ((List.prefix_append_right_inj _).1 ht) with rfl | ⟨r, rfl, hr⟩
      · have := bal c
        simp
        omega
      · have := bal c
        have := ih r hr
        simp
        omega

theorem balanced_enc (F : Domino.Forest) : (enc F).count 1 = (enc F).count 0 := by
  induction F with
  | nil => rfl
  | node c f ic ih => simp [enc, ic, ih]; omega

/-! ## The words of the first kind -/

/-- The first kind: the row is x, the automaton accepts, and the last letter, if there is one, is a or b. -/
theorem rest_iff_fits (hf : ¬falls) (z : List (Fin 4)) : ∀ p x m st, Rest falls p x m st z ↔
    Survival.Fits p m st z ∧ rowOne z = x ∧ z.getLast?.getD p ≠ 2 ∧ z.getLast?.getD p ≠ 3 := by
  induction z with
  | nil =>
    intro p x m st
    simp [Rest, Survival.Fits, hf, rowOne, eq_comm]
    tauto
  | cons e z ih =>
    intro p x m st
    have hl : (e :: z).getLast?.getD p = z.getLast?.getD e := by simp [List.getLast?_cons]
    rw [hl]
    have row : ∀ a : Fin 2, a :: rowOne z = x ↔ x.head? = some a ∧ rowOne z = x.tail := by
      intro a
      cases x with
      | nil => simp
      | cons b x => simp [eq_comm]
    rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl
    · rw [rest_a, ih]
      have : rowOne (0 :: z) = 0 :: rowOne z := rfl
      rw [this, row]
      simp only [Survival.Fits, ite_true]
      tauto
    · have : rowOne (1 :: z) = 1 :: rowOne z := rfl
      rw [this, row]
      cases st with
      | nil => rw [rest_b_nil, ih]; simp only [Survival.Fits, one_ne_zero, ite_false, ite_true]; tauto
      | cons n st => rw [rest_b_cons, ih]; simp only [Survival.Fits, one_ne_zero, ite_false, ite_true]; tauto
    · have : rowOne (2 :: z) = rowOne z := rfl
      rw [this, rest_c, ih]
      simp [Survival.Fits]
    · have : rowOne (3 :: z) = rowOne z := rfl
      rw [this]
      rcases Survival.enat_cases m with rfl | ⟨k, rfl⟩
      · simp [rest_d_zero, Survival.Fits, hf]
      · rw [rest_d_succ, ih]
        simp [Survival.Fits]

end PaperUpper

/-- info: 'PaperUpper.hasSum_rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.hasSum_rest
