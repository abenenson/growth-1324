module

public import Tests.Paper.Upper.ForestSurvival
public import Tests.Paper.Upper.States

@[expose] public section

/-! # Survival of rows

The proposition on the survival of rows with the formulas `eq:back` and `eq:test`, and the three formulas of its
proof: `eq:ratio`, `eq:difference` and `eq:backstep`. -/

noncomputable section
open Growth1324.Upper Finset
open Growth1324.Upper.Survival (enc ones)
open scoped Classical

namespace PaperUpper

variable (R : Reader)

/-! ## The statement -/

/-- Formula `eq:back`: (Θf)(i) is the largest of the numbers (Γf)(i) and ((1 - H^j) Γf)(i) for j from 1 to 9. -/
theorem eq_back (f : Mask → ℝ) (i : Mask) :
    IsGreatest ({gap R f i} ∪ {x | ∃ j, 1 ≤ j ∧ j ≤ 9 ∧ x = gap R f i - descend R j (gap R f) i}) (back R f i) := by
  constructor
  · obtain ⟨j, hj, e⟩ := exists_mem_eq_sup' (s := range 10) (by simp)
      fun j => if j = 0 then gap R f i else gap R f i - ((drop R .nil)^[j] (gap R f)) i
    rw [back, e]
    by_cases h : j = 0
    · rw [ite_eq_left h]
      exact .inl rfl
    · rw [ite_eq_right h]
      exact .inr ⟨j, by omega, by have := mem_range.1 hj; omega, rfl⟩
  · rintro x (rfl | ⟨j, h1, h9, rfl⟩)
    · exact le_sup' (fun j => if j = 0 then gap R f i else gap R f i - ((drop R .nil)^[j] (gap R f)) i)
        (mem_range.2 (show 0 < 10 by omega))
    · have h := le_sup' (fun j => if j = 0 then gap R f i else gap R f i - ((drop R .nil)^[j] (gap R f)) i)
        (mem_range.2 (show j < 10 by omega))
      simp only [show j ≠ 0 by omega, ite_false] at h
      exact h

/-- Formula `eq:test`, the hypothesis of the proposition on the survival of rows. -/
theorem eq_test (k : ℕ) : Passes R k ↔ ∀ B : Domino.Forest, B ≠ .nil → size B ≤ 9 → ∀ i, Site i →
    (back R)^[k] (fun j => child R B j - R.r (before 1 B) * child R (trim B) j) i ≤ 0 := Iff.rfl

/-- The smallest price. -/
def leastPrice : ℝ := least R.r

theorem leastPrice_pos : 0 < leastPrice R := least_pos R.r_pos

theorem leastPrice_le (i : Mask) : leastPrice R ≤ R.r i := least_le R.r i

/-- **Proposition (Survival of rows).** If `eq:test` holds for k, then `eq:rowbound` holds with
C = (min r_i)^(-(k+8)), for every row x, also with unmatched signs, and for every N. -/
theorem proposition_rows (k : ℕ) (test : Passes R k) : RowBound R (leastPrice R ^ (-(k + 8 : ℤ))) := by
  rw [rowBound_iff]
  intro N x
  have e := Survival.equations R
  set c := leastPrice R with hc
  have c0 : 0 < c := leastPrice_pos R
  have c1 : c ≤ 1 := (leastPrice_le R 0).trans (R.r_le 0)
  have key : ∀ x : List (Fin 2), Survival.run R x ones ⊤ [] 0 * c ^ min (x.count 0) (k + 8) ≤ price R 0 x := by
    intro x
    induction x using List.reverseRecOn with
    | nil => simp [Survival.run_nil, ones, price]
    | append_singleton x a ih =>
      rcases Survival.fin2_cases a with rfl | rfl
      · have hr : c ≤ R.r (Survival.maskFrom 0 x) := leastPrice_le R _
        have hr0 := R.r_pos (Survival.maskFrom 0 x)
        rw [Survival.price_open, List.count_append]
        change Survival.run R (x ++ [0]) ones ⊤ [] 0 * c ^ min (x.count 0 + 1) (k + 8) ≤ _
        by_cases hx : k + 8 ≤ x.count 0
        · rw [min_eq_right hx] at ih
          rw [min_eq_right (by omega)]
          calc Survival.run R (x ++ [0]) ones ⊤ [] 0 * c ^ (k + 8)
              ≤ R.r (Survival.maskFrom 0 x) * Survival.run R x ones ⊤ [] 0 * c ^ (k + 8) :=
                mul_le_mul_of_nonneg_right (e.open_le test x hx) (pow_pos c0 _).le
            _ = R.r (Survival.maskFrom 0 x) * (Survival.run R x ones ⊤ [] 0 * c ^ (k + 8)) := by ring
            _ ≤ R.r (Survival.maskFrom 0 x) * price R 0 x := mul_le_mul_of_nonneg_left ih hr0.le
            _ = _ := mul_comm _ _
        · rw [min_eq_left (by omega)] at ih
          rw [min_eq_left (by omega)]
          calc Survival.run R (x ++ [0]) ones ⊤ [] 0 * c ^ (x.count 0 + 1)
              ≤ Survival.run R x ones ⊤ [] 0 * c ^ (x.count 0 + 1) :=
                mul_le_mul_of_nonneg_right (Survival.run_open_le x) (pow_pos c0 _).le
            _ = Survival.run R x ones ⊤ [] 0 * c ^ x.count 0 * c := by ring
            _ ≤ price R 0 x * c := mul_le_mul_of_nonneg_right ih c0.le
            _ ≤ price R 0 x * R.r (Survival.maskFrom 0 x) :=
                mul_le_mul_of_nonneg_left hr (Entropy.price_pos R 0 x).le
      · rw [Survival.run_closing, Survival.price_close, List.count_append]
        exact ih
  refine (Survival.legal_sum_le R N x).trans ?_
  have hn := Survival.run_one_nonneg R x ⊤ [] 0
  rw [zpow_neg, inv_mul_eq_div, le_div_iff₀ (zpow_pos c0 _), show (k + 8 : ℤ) = ((k + 8 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one c0.le c1 (min_le_right _ _)) hn).trans (key x)

/-! ## The parts of a row -/

/-- x_j, the part of x before its (j+1)st opening sign. If x has j opening signs, then this is x itself. -/
def rowPart : List (Fin 2) → ℕ → List (Fin 2)
  | [], _ => []
  | e :: x, j => if e = 0 then (match j with | 0 => [] | j + 1 => 0 :: rowPart x j) else 1 :: rowPart x j

theorem rowPart_a_zero (x) : rowPart (0 :: x) 0 = [] := by simp [rowPart]
theorem rowPart_a_succ (x j) : rowPart (0 :: x) (j + 1) = 0 :: rowPart x j := by simp [rowPart]
theorem rowPart_b (x j) : rowPart (1 :: x) j = 1 :: rowPart x j := by simp [rowPart]

theorem rowPart_zero (x : List (Fin 2)) : ∃ m, rowPart x 0 = List.replicate m 1 := by
  induction x with
  | nil => exact ⟨0, rfl⟩
  | cons e x ih =>
    rcases Survival.fin2_cases e with rfl | rfl
    · exact ⟨0, rowPart_a_zero x⟩
    · obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, by rw [rowPart_b, hm, List.replicate_succ]⟩

theorem rowPart_succ (x : List (Fin 2)) :
    ∀ j, j < x.count 0 → ∃ m, rowPart x (j + 1) = rowPart x j ++ 0 :: List.replicate m 1 := by
  induction x with
  | nil => intro j h; simp at h
  | cons e x ih =>
    intro j h
    rcases Survival.fin2_cases e with rfl | rfl
    · cases j with
      | zero =>
        obtain ⟨m, hm⟩ := rowPart_zero x
        exact ⟨m, by rw [rowPart_a_succ, rowPart_a_zero, hm]; rfl⟩
      | succ j =>
        obtain ⟨m, hm⟩ := ih j (by simpa using h)
        exact ⟨m, by rw [rowPart_a_succ, rowPart_a_succ, hm]; rfl⟩
    · obtain ⟨m, hm⟩ := ih j (by simpa using h)
      exact ⟨m, by rw [rowPart_b, rowPart_b, hm]; rfl⟩

theorem rowPart_all (x : List (Fin 2)) : ∀ j, x.count 0 ≤ j → rowPart x j = x := by
  induction x with
  | nil => intro j _; rfl
  | cons e x ih =>
    intro j h
    rcases Survival.fin2_cases e with rfl | rfl
    · cases j with
      | zero => simp at h
      | succ j => rw [rowPart_a_succ, ih j (by simpa using h)]
    · rw [rowPart_b, ih j (by simpa using h)]

theorem count_part (x : List (Fin 2)) : ∀ j, j ≤ x.count 0 → (rowPart x j).count 0 = j := by
  induction x with
  | nil => intro j h; simpa [rowPart, eq_comm] using h
  | cons e x ih =>
    intro j h
    rcases Survival.fin2_cases e with rfl | rfl
    · cases j with
      | zero => rw [rowPart_a_zero]; rfl
      | succ j => rw [rowPart_a_succ, List.count_cons_self, ih j (by simpa using h)]
    · rw [rowPart_b]
      simpa using ih j (by simpa using h)

theorem rowPart_split (x : List (Fin 2)) : ∀ m y w, rowPart x m = y ++ 0 :: w → rowPart x (y.count 0) = y := by
  induction x with
  | nil => intro m y w h; simp [rowPart] at h
  | cons e x ih =>
    intro m y w h
    rcases Survival.fin2_cases e with rfl | rfl
    · cases m with
      | zero => simp [rowPart_a_zero] at h
      | succ m =>
        rw [rowPart_a_succ] at h
        cases y with
        | nil => exact rowPart_a_zero x
        | cons a y =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          rw [List.count_cons_self, rowPart_a_succ, ih m y w h]
    · rw [rowPart_b] at h
      cases y with
      | nil => simp at h
      | cons a y =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        rw [rowPart_b, show (1 :: y : List (Fin 2)).count 0 = y.count 0 by simp, ih m y w h]

theorem maskFrom_eq_state (x : List (Fin 2)) : ∀ i, Survival.maskFrom i x = Entropy.run i x := by
  induction x with
  | nil => intro i; rfl
  | cons e x ih => intro i; exact ih _

/-! ## The sums of the proof -/

/-- The words that S_j counts: legal, with the first row x_j, and empty or with a or b at the end. -/
def Counted (x : List (Fin 2)) (j : ℕ) (z : List (Fin 4)) : Prop :=
  LegalWord z ∧ rowOne z = rowPart x j ∧ (z = [] ∨ z.getLast? = some 0 ∨ z.getLast? = some 1)

/-- S_j. -/
def S (x : List (Fin 2)) (j : ℕ) : ℝ := ∑' z : {z // Counted x j z}, weight R 0 z

theorem last_letter (z : List (Fin 4)) : (z = [] ∨ z.getLast? = some 0 ∨ z.getLast? = some 1) ↔
    z.getLast?.getD 1 ≠ 2 ∧ z.getLast?.getD 1 ≠ 3 := by
  rcases List.eq_nil_or_concat z with rfl | ⟨u, e, rfl⟩
  · simp
  · rcases Entropy.letter_cases e with rfl | rfl | rfl | rfl <;> simp

theorem endValue_first (f : Mask → ℝ) : endValue False R f = fun _ _ => f := by
  funext m st i
  simp [endValue]

theorem hasSum_S (x : List (Fin 2)) (j : ℕ) :
    HasSum (fun z : {z // Counted x j z} => weight R 0 z) (Survival.run R (rowPart x j) ones ⊤ [] 0) := by
  have h := hasSum_rest False R (fun _ => 1) 1 (by decide) (by decide) (rowPart x j) ⊤ [] 0
  rw [endValue_first] at h
  have h' := hasSum_words h (Q := Counted x j) fun z => by
    rw [Counted, rest_iff_fits False (fun h => h), last_letter, ← legal_iff, legal_iff_fits]
  simp only [term, mul_one] at h'
  exact h'

/-- ℒ_l: for l = 0 the empty word only, else the legal words that end with a and whose first row is the part of x up
to its l-th opening sign. -/
def UpTo (x : List (Fin 2)) : ℕ → List (Fin 4) → Prop
  | 0, z => z = []
  | l + 1, z => LegalWord z ∧ z.getLast? = some 0 ∧ rowOne z = rowPart x l ++ [0]

theorem hasSum_upTo (x : List (Fin 2)) (l : ℕ) (f : Mask → ℝ) :
    HasSum (fun z : {z // UpTo x (l + 1) z} => weight R 0 z * f (stateAfterWord 0 z))
      (Survival.run R (rowPart x l ++ [0]) (fun _ _ => f) ⊤ [] 0) := by
  have h := hasSum_rest False R f 1 (by decide) (by decide) (rowPart x l ++ [0]) ⊤ [] 0
  rw [endValue_first] at h
  have h' := hasSum_words h (Q := UpTo x (l + 1)) fun z => by
    rw [rest_iff_fits False (fun h => h), ← last_letter, UpTo, ← legal_iff, legal_iff_fits]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h3, .inr (.inl h2)⟩
    · rintro ⟨h1, h3, h2⟩
      refine ⟨h1, ?_, h3⟩
      rcases h2 with rfl | h2 | h2
      · simp [rowOne] at h3
      · exact h2
      · obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.1 h2
        rw [rowOne_append] at h3
        have := congrArg List.getLast? h3
        simp [rowOne] at this
  simpa only [term, last_eq] using h'

theorem hasSum_zero (x : List (Fin 2)) (f : Mask → ℝ) :
    HasSum (fun z : {z // UpTo x 0 z} => weight R 0 z * f (stateAfterWord 0 z)) (f 0) := by
  have : Unique {z // UpTo x 0 z} := ⟨⟨⟨[], rfl⟩⟩, fun z => Subtype.ext z.2⟩
  have h := hasSum_unique fun z : {z // UpTo x 0 z} => weight R 0 z * f (stateAfterWord 0 z)
  have e : (default : {z // UpTo x 0 z}).1 = [] := (default : {z // UpTo x 0 z}).2
  rw [e] at h
  simpa [weight, stateAfterWord, rowTwo, Entropy.rowTwo, Entropy.run] using h

theorem run_replicate (n : ℕ) (y : List (Fin 2)) :
    Survival.run R (y ++ List.replicate n 1) ones = Survival.run R y ones := by
  rw [Survival.run_append, Survival.run_closings]

/-- S_j by the parts before the j-th opening sign. -/
theorem S_eq (x : List (Fin 2)) (j : ℕ) : S R x j = Survival.run R (rowPart x j) ones ⊤ [] 0 := (hasSum_S R x j).tsum_eq

theorem S_succ (x : List (Fin 2)) (j : ℕ) (h : j < x.count 0) :
    S R x (j + 1) = Survival.run R (rowPart x j ++ [0]) ones ⊤ [] 0 := by
  obtain ⟨m, hm⟩ := rowPart_succ x j h
  rw [S_eq, hm, show rowPart x j ++ 0 :: List.replicate m 1 = rowPart x j ++ [0] ++ List.replicate m 1 by simp,
    run_replicate]

/-- **Formula `eq:ratio`.** S_j ≤ r_i S_(j-1) for j ≥ k + 9, where i is the state directly before the j-th opening
sign of x. The hypothesis is `eq:test`. The series S_j converges. -/
theorem eq_ratio (k : ℕ) (test : Passes R k) (x : List (Fin 2)) (j : ℕ) (hj : j ≤ x.count 0) (large : k + 9 ≤ j) :
    (Summable fun z : {z // Counted x j z} => weight R 0 z) ∧
      S R x j ≤ R.r (Entropy.run 0 (rowPart x (j - 1))) * S R x (j - 1) := by
  refine ⟨(hasSum_S R x j).summable, ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
  rw [Nat.add_sub_cancel, S_succ R x j (by omega), S_eq, ← maskFrom_eq_state]
  exact (Survival.equations R).open_le test (rowPart x j) (by rw [count_part x j (by omega)]; omega)

/-- **Formula `eq:difference`.** Let i ≠ 0 be the state directly before the j-th opening sign of x. Then there are a
pending opening sign, the l-th one of x with j - 9 ≤ l < j, and a forest B with j - l vertices such that the part w of
x between the two signs and the j-th sign give B after some closing signs. We have ι(B) = i, and S_j - r_i S_(j-1) is
the sum of W(z) f(z) over ℒ_l with f = U_B - r_i U_B°. The last series converges. -/
theorem eq_difference (x : List (Fin 2)) (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ x.count 0) (i : Mask)
    (hi : i = Entropy.run 0 (rowPart x (j - 1))) (nonzero : i ≠ 0) :
    ∃ (l : ℕ) (w : List (Fin 2)) (n : ℕ) (B : Domino.Forest), 1 ≤ l ∧ l < j ∧ j ≤ l + 9 ∧
      rowPart x (j - 1) = rowPart x (l - 1) ++ 0 :: w ∧ PendingAfter (rowPart x (l - 1)) w ∧
      enc B = w ++ 0 :: List.replicate n 1 ∧ size B = j - l ∧ before 1 B = i ∧
      HasSum (fun z : {z // UpTo x l z} =>
        weight R 0 z * (child R B (stateAfterWord 0 z) - R.r i * child R (trim B) (stateAfterWord 0 z)))
        (S R x j - R.r i * S R x (j - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [Nat.add_sub_cancel] at hi ⊢
  have hi' : i = Survival.maskFrom 0 (rowPart x j) := by rw [maskFrom_eq_state, hi]
  obtain ⟨y, F, t, hxy, hb, hs⟩ := Survival.recent_split (rowPart x j) (hi' ▸ nonzero)
  rw [← hi'] at hb
  set B := Survival.complete .nil (F :: t) with hB
  have hsB : size B = size F + Survival.vertices t + 1 := by
    rw [hB, Survival.size_complete, Survival.vertices]
    simp only [size]
    omega
  have hy : rowPart x (y.count 0) = y := rowPart_split x j y _ hxy
  have hcount : j = y.count 0 + 1 + (size F + Survival.vertices t) := by
    rw [← count_part x j (by omega), hxy]
    simp [Survival.count_enc, Survival.count_pre]
    omega
  have hencB : enc B = Survival.pre t ++ enc F ++ 0 :: List.replicate (F :: t).length 1 := by
    rw [hB, ← Survival.enc_complete]
    simp [Survival.pre, enc]
  refine ⟨y.count 0 + 1, Survival.pre t ++ enc F, (F :: t).length, B, by omega, by omega, by omega, ?_, ?_,
      hencB, by omega,
    hb, ?_⟩
  · rw [Nat.add_sub_cancel, hy, hxy]
  · rw [pendingAfter_iff]
    intro v hv
    refine prefix_enc B v (hv.trans ?_)
    rw [hencB]
    exact List.prefix_append _ _
  · have e := Survival.equations R
    let K := Survival.run R (Survival.pre t ++ enc F ++ [0]) ones
    let L := Survival.run R (Survival.pre t ++ enc F) ones
    have bK : Survival.SBdd K := Survival.sbdd_ones.run R _
    have bL : Survival.SBdd L := Survival.sbdd_ones.run R _
    have hK : ∀ m st i, K m st i = Survival.read R B Survival.one m i := by
      refine Survival.run_complete (n := (F :: t).length) ?_
      rw [hencB]
      simp
    have hL : ∀ m st i, L m st i = Survival.read R (trim B) Survival.one m i := by
      refine Survival.run_complete (n := t.length) ?_
      rw [hB, Survival.trim_complete_leaf]
      exact Survival.enc_complete t F
    have h := hasSum_upTo R x (y.count 0) fun j => child R B j - R.r i * child R (trim B) j
    rw [hy] at h
    have same : Survival.run R [0] (fun _ _ j => child R B j - R.r i * child R (trim B) j) =
        Survival.run R [0] (K - R.r i • L) := by
      funext m st j
      rw [Survival.run_open, Survival.run_open, Survival.run_nil, Survival.run_nil]
      change Survival.gapVal R (fun _ j => child R B j - R.r i * child R (trim B) j) m j =
        Survival.gapVal R (fun m' j => K 0 (m' :: st) j - R.r i * L 0 (m' :: st) j) m j
      congr 1
      funext m' j
      rw [hK, hL, e.child_eq, e.child_eq]
    rw [Survival.run_append, same, ← Survival.run_append, Survival.run_sub_smul R _ bK bL] at h
    have e1 : Survival.run R (y ++ [0]) K = Survival.run R (rowPart x j ++ [0]) ones := by
      rw [← Survival.run_append, hxy]
      simp
    have e2 : Survival.run R (y ++ [0]) L = Survival.run R (rowPart x j) ones := by
      rw [← Survival.run_append, hxy]
      simp
    rw [e1, e2] at h
    rw [S_succ R x j (by omega), S_eq]
    exact h

theorem pops_le {K : Survival.StackVal} {g : Mask → ℝ} (h : ∀ m st i, K m st i ≤ g i) (n : ℕ) :
    ∀ m st i, Survival.run R (List.replicate n 1) K m st i ≤ g i := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro m st i
    rw [List.replicate_succ, Survival.run_close]
    cases st with
    | nil => exact ih m [] i
    | cons k st => exact ih (m + k) st i

/-- **Formula `eq:backstep`.** For every function f and 1 ≤ l ≤ n the sum of W(z) f(z) over ℒ_l is at most the sum of
W(z) (Θf)(z) over ℒ_(l-1). Here n is the number of opening signs of x. The series converge. -/
theorem eq_backstep (x : List (Fin 2)) (f : Mask → ℝ) (l : ℕ) (h1 : 1 ≤ l) (hl : l ≤ x.count 0) :
    (∀ l (f : Mask → ℝ), Summable fun z : {z // UpTo x l z} => weight R 0 z * f (stateAfterWord 0 z)) ∧
    ∑' z : {z // UpTo x l z}, weight R 0 z * f (stateAfterWord 0 z) ≤
      ∑' z : {z // UpTo x (l - 1) z}, weight R 0 z * back R f (stateAfterWord 0 z) := by
  have e := Survival.equations R
  have bf : ∀ f : Mask → ℝ, Survival.SBdd fun _ _ => f := by
    intro f
    obtain ⟨C, hC⟩ := exists_bound f
    exact ⟨C, fun _ _ i => hC i⟩
  refine ⟨fun l f => ?_, ?_⟩
  · cases l with
    | zero => exact (hasSum_zero R x f).summable
    | succ l => exact (hasSum_upTo R x l f).summable
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [Nat.add_sub_cancel, (hasSum_upTo R x l f).tsum_eq]
  have one : ∀ m st i, Survival.run R [0] (fun _ _ => f) m st i ≤ back R f i := by
    intro m st i
    rw [Survival.run_open, Survival.run_nil]
    exact e.gapVal_le_back f m i
  cases l with
  | zero =>
    rw [(hasSum_zero R x (back R f)).tsum_eq]
    obtain ⟨m, hm⟩ := rowPart_zero x
    rw [hm, Survival.run_append]
    exact pops_le R one m ⊤ [] 0
  | succ l =>
    rw [(hasSum_upTo R x l (back R f)).tsum_eq]
    obtain ⟨m, hm⟩ := rowPart_succ x l (by omega)
    rw [hm, show rowPart x l ++ 0 :: List.replicate m 1 ++ [0] =
        (rowPart x l ++ [0]) ++ (List.replicate m 1 ++ [0]) by simp,
      Survival.run_append]
    refine Survival.run_mono R _ ((bf f).run R _) (bf _) (fun k st i _ => ?_) ⊤ [] 0 Survival.site_zero
    rw [Survival.run_append]
    exact pops_le R one m k st i

end PaperUpper

/-- info: 'PaperUpper.proposition_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.proposition_rows

/-- info: 'PaperUpper.eq_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_back

/-- info: 'PaperUpper.eq_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_ratio

/-- info: 'PaperUpper.eq_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_difference

/-- info: 'PaperUpper.eq_backstep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperUpper.eq_backstep
