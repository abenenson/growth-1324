module

public import Growth1324.Upper.Survival.Read
public import Mathlib.Algebra.BigOperators.Fin

/-! # Legal words and the process with a stack of reserves

`run R x K m st i` reads the first row `x` letter by letter. The innermost pending opening has reserve `m`. The stack
`st` holds, for each pending opening, how much further the second row may descend for the next one outside. The
outermost reserve is `⊤`. A closing without a pending opening changes nothing.

`legal_sum_le`: the weight of all legal words of length `T` with first row `x` is at most the value of the process.
-/

@[expose] public section
noncomputable section
open Domino Finset
open scoped Classical

namespace Growth1324.Upper.Survival

/-- A value for every reserve, stack and mask. -/
abbrev StackVal := ℕ∞ → List ℕ∞ → Mask → ℝ

/-- A closing of the first row. -/
def pop (K : StackVal) : StackVal
  | m, [], i => K m [] i
  | m, n :: st, i => K (m + n) st i

variable (R : Reader)

/-- An opening of the first row, after a gap. -/
def push (K : StackVal) : StackVal := fun m st i => gapVal R (fun m' j => K 0 (m' :: st) j) m i

def run : List (Fin 2) → StackVal → StackVal
  | [], K => K
  | e :: x, K => if e = 0 then push R (run x K) else pop (run x K)

theorem run_nil (K : StackVal) : run R [] K = K := rfl
theorem run_open (x : List (Fin 2)) (K : StackVal) : run R (0 :: x) K = push R (run R x K) := by simp [run]
theorem run_close (x : List (Fin 2)) (K : StackVal) : run R (1 :: x) K = pop (run R x K) := by simp [run]

theorem run_append (x y : List (Fin 2)) (K : StackVal) : run R (x ++ y) K = run R x (run R y K) := by
  induction x with
  | nil => rfl
  | cons e x ih => simp only [List.cons_append, run, ih]

theorem fin2_cases (e : Fin 2) : e = 0 ∨ e = 1 := by omega

def SBdd (K : StackVal) : Prop := ∃ C, ∀ m st i, |K m st i| ≤ C

theorem abs_run_le {C : ℝ} (hC : 0 ≤ C) (x : List (Fin 2)) {K : StackVal} (h : ∀ m st i, |K m st i| ≤ C) :
    ∀ m st i, |run R x K m st i| ≤ C := by
  induction x with
  | nil => exact h
  | cons e x ih =>
    intro m st i
    rcases fin2_cases e with rfl | rfl
    · rw [run_open]
      exact abs_gapVal_le R hC (fun m' j => ih 0 (m' :: st) j) m i
    · rw [run_close]
      cases st with
      | nil => exact ih m [] i
      | cons n st => exact ih (m + n) st i

theorem SBdd.run {K : StackVal} (h : SBdd K) (x : List (Fin 2)) : SBdd (run R x K) := by
  obtain ⟨C, hK⟩ := h
  exact ⟨C, abs_run_le R ((abs_nonneg _).trans (hK 0 [] 0)) x hK⟩

theorem SBdd.top {K : StackVal} (h : SBdd K) (st : List ℕ∞) : Bdd fun m' j => K 0 (m' :: st) j := by
  obtain ⟨C, hK⟩ := h
  exact ⟨C, fun m i => hK 0 (m :: st) i⟩

/-- Reading a complete forest leaves the stack as it is. -/
theorem run_enc_aux (F : Forest) (y : List (Fin 2)) (enc : Forest → List (Fin 2))
    (e0 : enc .nil = []) (e1 : ∀ c f, enc (.node c f) = 0 :: (enc c ++ 1 :: enc f)) (K : StackVal)
    (m : ℕ∞) (st : List ℕ∞) (i : Mask) :
    run R (enc F ++ y) K m st i = read R F (fun n => run R y K n st) m i := by
  induction F generalizing y m st i with
  | nil => rw [e0]; rfl
  | node c f ic ih =>
    rw [e1, List.cons_append, List.append_assoc, List.cons_append, run_open, read_node]
    unfold push
    congr 1
    funext m' j
    rw [ic]
    congr 1
    funext n j'
    rw [run_close]
    change run R (enc f ++ y) K (n + m') st j' = _
    rw [ih, add_comm]

/-! ## The automaton of the legal words -/

/-- `Fits p m st z`: the word `z` can follow a letter `p` when the reserves are `m` and `st`. -/
def Fits : Fin 4 → ℕ∞ → List ℕ∞ → List (Fin 4) → Prop
  | _, _, _, [] => True
  | p, m, st, e :: z =>
    if e = 0 then p ≠ 2 ∧ Fits 0 0 (m :: st) z
    else if e = 1 then p ≠ 2 ∧ p ≠ 3 ∧
      match st with
      | [] => Fits 1 m [] z
      | n :: st' => Fits 1 (m + n) st' z
    else if e = 2 then Fits 2 (m + 1) st z
    else m ≠ 0 ∧ Fits 3 (m - 1) st z

/-- An opening that is pending at the end of `h`, below `j` later ones, with reserve `k`. -/
def Level (h : List (Fin 4)) (j : ℕ) (k : ℕ∞) : Prop :=
  k = ⊤ ∨ ∃ w, w <:+ h ∧ w.head? = some 0 ∧ (∀ v, v <+: w → v ≠ [] → v.count 1 < v.count 0) ∧
    w.count 1 + j < w.count 0 ∧ (w.count 2 : ℕ∞) = k + w.count 3

def Levels (h : List (Fin 4)) : ℕ → ℕ∞ → List ℕ∞ → Prop
  | _, m, [] => m = ⊤
  | j, m, n :: st => Level h j m ∧ Levels h (j + 1) (m + n) st

theorem pre_snoc {v w : List (Fin 4)} {e : Fin 4} (h : v <+: w ++ [e]) : v <+: w ∨ v = w ++ [e] := by
  rcases List.prefix_concat_iff.1 h with h | h
  · exact .inr h
  · exact .inl h

theorem Level.snoc {h : List (Fin 4)} {j j' : ℕ} {k k' : ℕ∞} (e : Fin 4) (hl : Level h j k) (ht : k = ⊤ → k' = ⊤)
    (hj : ([e] : List (Fin 4)).count 1 + j' ≤ j + ([e] : List (Fin 4)).count 0)
    (hk : k' + ([e] : List (Fin 4)).count 3 = k + ([e] : List (Fin 4)).count 2) : Level (h ++ [e]) j' k' := by
  rcases hl with hl | ⟨w, hw, h0, hv, h1, h2⟩
  · exact .inl (ht hl)
  · refine .inr ⟨w ++ [e], ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := hw
      exact ⟨u, by simp⟩
    · cases w with
      | nil => simp at h0
      | cons a w => simpa using h0
    · intro v hp hne
      rcases pre_snoc hp with hp | rfl
      · exact hv v hp hne
      · rw [List.count_append, List.count_append]
        omega
    · rw [List.count_append, List.count_append]
      omega
    · rw [List.count_append, List.count_append]
      push_cast
      rw [h2, add_right_comm, ← hk]
      ring

theorem Levels.snoc_a {h : List (Fin 4)} (st : List ℕ∞) : ∀ {j : ℕ} {m : ℕ∞}, Levels h j m st →
    Levels (h ++ [0]) (j + 1) m st := by
  induction st with
  | nil => intro j m hl; exact hl
  | cons n st ih => intro j m hl; exact ⟨hl.1.snoc 0 id (by simp) (by simp), ih hl.2⟩

theorem Levels.snoc_b {h : List (Fin 4)} (st : List ℕ∞) : ∀ {j : ℕ} {m : ℕ∞}, Levels h (j + 1) m st →
    Levels (h ++ [1]) j m st := by
  induction st with
  | nil => intro j m hl; exact hl
  | cons n st ih => intro j m hl; exact ⟨hl.1.snoc 1 id (by simp; omega) (by simp), ih hl.2⟩

theorem Levels.snoc_c {h : List (Fin 4)} (st : List ℕ∞) : ∀ {j : ℕ} {m : ℕ∞}, Levels h j m st →
    Levels (h ++ [2]) j (m + 1) st := by
  induction st with
  | nil => intro j m hl; change m + 1 = ⊤; rw [show m = ⊤ from hl]; rfl
  | cons n st ih =>
    intro j m hl
    refine ⟨hl.1.snoc 2 (by rintro rfl; rfl) (by simp) (by simp), ?_⟩
    rw [add_right_comm]
    exact ih hl.2

theorem Levels.snoc_d {h : List (Fin 4)} (st : List ℕ∞) : ∀ {j : ℕ} {m : ℕ∞}, Levels h j (m + 1) st →
    Levels (h ++ [3]) j m st := by
  induction st with
  | nil =>
    intro j m hl
    change m = ⊤
    have : m + 1 = ⊤ := hl
    simpa using this
  | cons n st ih =>
    intro j m hl
    refine ⟨hl.1.snoc 3 (fun e => by simpa using e) (by simp) (by simp), ih ?_⟩
    rw [add_right_comm]
    exact hl.2

/-- A closing of the second row without reserve completes a forbidden word. -/
theorem Levels.not_zero {h : List (Fin 4)} {st : List ℕ∞} (hl : Levels h 0 0 st) :
    ∃ w, w <:+: h ++ [3] ∧ Forbidden w := by
  cases st with
  | nil => exact absurd hl (by simp [Levels])
  | cons n st =>
    rcases hl.1 with hl | ⟨w, hw, h0, hv, h1, h2⟩
    · exact absurd hl (by simp)
    · obtain ⟨u, rfl⟩ := hw
      refine ⟨w ++ [3], ⟨u, [], by simp⟩, .inr (.inr (.inr ⟨?_, ?_, ?_⟩))⟩
      · cases w with
        | nil => simp at h0
        | cons a w => simpa using h0
      · intro v hp hne
        rcases pre_snoc hp with hp | rfl
        · exact hv v hp hne
        · rw [List.count_append, List.count_append]
          simp
          omega
      · rw [zero_add] at h2
        have : w.count 2 = w.count 3 := by exact_mod_cast h2
        rw [List.count_append, List.count_append, this]
        simp

theorem fits_of_legal (z : List (Fin 4)) : ∀ (h : List (Fin 4)) (p : Fin 4) (m : ℕ∞) (st : List ℕ∞),
    (p = 2 ∨ p = 3 → ∃ h', h = h' ++ [p]) → Levels h 0 m st → Legal (h ++ z) → Fits p m st z := by
  induction z with
  | nil => intro h p m st _ _ _; trivial
  | cons e z ih =>
    intro h p m st hp hl hz
    have hz' : Legal ((h ++ [e]) ++ z) := by simpa using hz
    have pair : ∀ q : Fin 4, p = q → (q = 2 ∨ q = 3) → [q, e] <:+: h ++ e :: z := by
      rintro q rfl hq
      obtain ⟨h', rfl⟩ := hp hq
      exact ⟨h', z, by simp⟩
    have n20 : e = 0 → p ≠ 2 := by
      rintro rfl rfl
      exact hz _ (pair 2 rfl (.inl rfl)) (.inr (.inr (.inl rfl)))
    have n21 : e = 1 → p ≠ 2 := by
      rintro rfl rfl
      exact hz _ (pair 2 rfl (.inl rfl)) (.inl rfl)
    have n31 : e = 1 → p ≠ 3 := by
      rintro rfl rfl
      exact hz _ (pair 3 rfl (.inr rfl)) (.inr (.inl rfl))
    have hlast : ∀ q : Fin 4, q = e → (q = 2 ∨ q = 3 → ∃ h', h ++ [e] = h' ++ [q]) := by
      rintro q rfl _
      exact ⟨h, rfl⟩
    unfold Fits
    have he : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases he with rfl | rfl | rfl | rfl
    · rw [ite_eq_left rfl]
      refine ⟨n20 rfl, ih _ 0 0 (m :: st) (hlast 0 rfl) ⟨.inr ⟨[0], ⟨h, rfl⟩, rfl, ?_, by simp, by simp⟩, ?_⟩ hz'⟩
      · intro v hv hne
        rcases List.prefix_cons_iff.1 hv with rfl | ⟨t, rfl, ht⟩
        · exact absurd rfl hne
        · rw [List.prefix_nil.1 ht]
          simp
      · exact Levels.snoc_a st (by rwa [zero_add])
    · rw [ite_eq_right (by decide), ite_eq_left rfl]
      refine ⟨n21 rfl, n31 rfl, ?_⟩
      cases st with
      | nil => exact ih _ 1 m [] (hlast 1 rfl) hl hz'
      | cons n st => exact ih _ 1 (m + n) st (hlast 1 rfl) (Levels.snoc_b st hl.2) hz'
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      exact ih _ 2 (m + 1) st (hlast 2 rfl) (Levels.snoc_c st hl) hz'
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      rcases enat_cases m with rfl | ⟨k, rfl⟩
      · obtain ⟨w, hw, hf⟩ := Levels.not_zero hl
        refine absurd hf (hz' w (hw.trans ⟨[], z, by simp⟩))
      · refine ⟨enat_succ_ne k, ?_⟩
        rw [enat_pred]
        exact ih _ 3 k st (hlast 3 rfl) (Levels.snoc_d st hl) hz'

/-! ## The weight of the legal words -/

/-- The weight of all words of length `T` that fit and have first row `x`. -/
def mass (T : ℕ) (p : Fin 4) (x : List (Fin 2)) (m : ℕ∞) (st : List ℕ∞) (i : Mask) : ℝ :=
  ∑ z : Fin T → Fin 4,
    if Fits p m st (List.ofFn z) ∧ rowOne (List.ofFn z) = x then weight R i (List.ofFn z) else 0

/-- The value that bounds the mass, by the last letter. -/
def bound (p : Fin 4) (x : List (Fin 2)) (m : ℕ∞) (st : List ℕ∞) (i : Mask) : ℝ :=
  match x with
  | [] => 1
  | e :: x =>
    if e = 0 then
      if p = 2 then R.s * tokenVal R (fun m' j => run R x (fun _ _ _ => 1) 0 (m' :: st) j) m i
      else run R (0 :: x) (fun _ _ _ => 1) m st i
    else if p = 2 ∨ p = 3 then 0 else run R (1 :: x) (fun _ _ _ => 1) m st i

theorem run_one_nonneg (x : List (Fin 2)) : ∀ m st i, 0 ≤ run R x (fun _ _ _ => 1) m st i := by
  induction x with
  | nil => intro m st i; exact zero_le_one
  | cons e x ih =>
    intro m st i
    have hb : SBdd (run R x fun _ _ _ => 1) := SBdd.run R ⟨1, fun _ _ _ => by simp⟩ x
    rcases fin2_cases e with rfl | rfl
    · rw [run_open]
      exact gapVal_nonneg R (hb.top st) (fun m' j => ih 0 (m' :: st) j) m i
    · rw [run_close]
      cases st with
      | nil => exact ih m [] i
      | cons n st => exact ih (m + n) st i

theorem bdd_run_one (x : List (Fin 2)) (st : List ℕ∞) :
    Bdd fun m' j => run R x (fun _ _ _ => 1) 0 (m' :: st) j :=
  (SBdd.run R ⟨1, fun _ _ _ => by simp⟩ x : SBdd (run R x fun _ _ _ => 1)).top st

theorem bound_nonneg (p : Fin 4) (x : List (Fin 2)) (m : ℕ∞) (st : List ℕ∞) (i : Mask) : 0 ≤ bound R p x m st i := by
  unfold bound
  cases x with
  | nil => exact zero_le_one
  | cons e x =>
    dsimp only
    split
    · split
      · exact mul_nonneg R.s_pos.le (tokenVal_nonneg R (bdd_run_one R x st) (fun m' j => run_one_nonneg R x 0 _ j) m i)
      · exact run_one_nonneg R _ m st i
    · split
      · exact le_rfl
      · exact run_one_nonneg R _ m st i

theorem bound_row (p : Fin 4) (hp : p ≠ 2) (hp' : p ≠ 3) (x : List (Fin 2)) (m : ℕ∞) (st : List ℕ∞) (i : Mask) :
    bound R p x m st i = run R x (fun _ _ _ => 1) m st i := by
  unfold bound
  cases x with
  | nil => rfl
  | cons e x => rcases fin2_cases e with rfl | rfl <;> simp [hp, hp']

theorem mass_zero (p : Fin 4) (x : List (Fin 2)) (m : ℕ∞) (st : List ℕ∞) (i : Mask) :
    mass R 0 p x m st i = if x = [] then 1 else 0 := by
  simp [mass, Fits, rowOne, weight, eq_comm]

theorem mass_succ (T : ℕ) (p : Fin 4) (x : List (Fin 2)) (m : ℕ∞) (st : List ℕ∞) (i : Mask) :
    mass R (T + 1) p x m st i = ∑ e : Fin 4, ∑ z : Fin T → Fin 4,
      if Fits p m st (e :: List.ofFn z) ∧ rowOne (e :: List.ofFn z) = x then weight R i (e :: List.ofFn z) else 0 := by
  rw [mass, ← (Fin.consEquiv fun _ : Fin (T + 1) => Fin 4).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => sum_congr rfl fun z _ => ?_
  have : List.ofFn ((Fin.consEquiv fun _ : Fin (T + 1) => Fin 4) (e, z)) = e :: List.ofFn z := by
    rw [List.ofFn_succ]
    simp [Fin.consEquiv]
  rw [this]

theorem ite_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (a : ℝ) :
    (if P then a else 0) = if Q then a else 0 := by
  by_cases hQ : Q <;> simp [h, hQ]

theorem ite_mul_sum {ι : Type*} (s : Finset ι) (P Q : ι → Prop) [∀ z, Decidable (P z)] [∀ z, Decidable (Q z)]
    (w : ι → ℝ) (a : ℝ) (c : Prop) [Decidable c]
    (h : ∀ z, P z ↔ c ∧ Q z) :
    (∑ z ∈ s, if P z then a * w z else 0) = if c then a * ∑ z ∈ s, (if Q z then w z else 0) else 0 := by
  by_cases hc : c
  · simp only [h, hc, true_and, ite_true, mul_sum, mul_ite, mul_zero]
  · simp [h, hc]

theorem mass_a (T : ℕ) (p : Fin 4) (x : List (Fin 2)) (m : ℕ∞) (st : List ℕ∞) (i : Mask) :
    (∑ z : Fin T → Fin 4, if Fits p m st (0 :: List.ofFn z) ∧ rowOne (0 :: List.ofFn z) = 0 :: x
      then weight R i (0 :: List.ofFn z) else 0) = if p ≠ 2 then R.α * mass R T 0 x 0 (m :: st) i else 0 := by
  refine ite_mul_sum univ _ _ (fun z => weight R i (List.ofFn z)) _ _ fun z => ?_
  simp [Fits, rowOne, and_assoc]

theorem mass_b (T : ℕ) (p : Fin 4) (hp : p ≠ 2) (hp' : p ≠ 3) (x : List (Fin 2)) (m : ℕ∞) (st : List ℕ∞)
    (i : Mask) :
    (∑ z : Fin T → Fin 4, if Fits p m st (1 :: List.ofFn z) ∧ rowOne (1 :: List.ofFn z) = 1 :: x
      then weight R i (1 :: List.ofFn z) else 0) = pop (mass R T 1 x) m st i := by
  cases st with
  | nil =>
    change _ = mass R T 1 x m [] i
    refine sum_congr rfl fun z _ => ite_iff ?_ _
    simp [Fits, rowOne, hp, hp']
  | cons n st =>
    change _ = mass R T 1 x (m + n) st i
    refine sum_congr rfl fun z _ => ite_iff ?_ _
    simp [Fits, rowOne, hp, hp']

theorem mass_c (T : ℕ) (p : Fin 4) (x : List (Fin 2)) (m : ℕ∞) (st : List ℕ∞) (i : Mask) :
    (∑ z : Fin T → Fin 4, if Fits p m st (2 :: List.ofFn z) ∧ rowOne (2 :: List.ofFn z) = x
      then weight R i (2 :: List.ofFn z) else 0) = R.q i * mass R T 2 x (m + 1) st (up i) := by
  rw [mass, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_ite, mul_zero]
  rfl

theorem mass_d (T : ℕ) (p : Fin 4) (x : List (Fin 2)) (m : ℕ∞) (st : List ℕ∞) (i : Mask) :
    (∑ z : Fin T → Fin 4, if Fits p m st (3 :: List.ofFn z) ∧ rowOne (3 :: List.ofFn z) = x
      then weight R i (3 :: List.ofFn z) else 0)
      = if m ≠ 0 then R.s * (1 - R.q i) * mass R T 3 x (m - 1) st (down i) else 0 := by
  refine ite_mul_sum univ _ _ (fun z => weight R (down i) (List.ofFn z)) _ _ fun z => ?_
  · change (m ≠ 0 ∧ Fits 3 (m - 1) st (List.ofFn z)) ∧ _ ↔ _
    rw [and_assoc]
    rfl

theorem mass_a_none (T : ℕ) (p : Fin 4) (x : List (Fin 2)) (hx : ∀ y, x ≠ 0 :: y) (m : ℕ∞) (st : List ℕ∞) (i : Mask) :
    (∑ z : Fin T → Fin 4, if Fits p m st (0 :: List.ofFn z) ∧ rowOne (0 :: List.ofFn z) = x
      then weight R i (0 :: List.ofFn z) else 0) = 0 := by
  refine sum_eq_zero fun z _ => ite_eq_right ?_
  rintro ⟨-, h⟩
  exact hx (rowOne (List.ofFn z)) (by rw [← h]; rfl)

theorem mass_b_none (T : ℕ) (p : Fin 4) (x : List (Fin 2)) (hx : p = 2 ∨ p = 3 ∨ ∀ y, x ≠ 1 :: y) (m : ℕ∞)
    (st : List ℕ∞) (i : Mask) :
    (∑ z : Fin T → Fin 4, if Fits p m st (1 :: List.ofFn z) ∧ rowOne (1 :: List.ofFn z) = x
      then weight R i (1 :: List.ofFn z) else 0) = 0 := by
  refine sum_eq_zero fun z _ => ite_eq_right ?_
  rintro ⟨h', h⟩
  rcases hx with hx | hx | hx
  · exact h'.1 hx
  · exact h'.2.1 hx
  · exact hx (rowOne (List.ofFn z)) (by rw [← h]; rfl)

theorem mass_le (T : ℕ) : ∀ p x m st i, mass R T p x m st i ≤ bound R p x m st i := by
  induction T with
  | zero =>
    intro p x m st i
    rw [mass_zero]
    split
    · next h => rw [h]; exact le_rfl
    · exact bound_nonneg R p x m st i
  | succ T ih =>
    intro p x m st i
    have h1 := R.q_pos i
    have h2 := cl_pos R i
    have h3 := R.s_pos
    have h4 := α_pos R
    have h5 := R.s_lt
    rw [mass_succ, Fin.sum_univ_four, mass_c, mass_d]
    have hc := mul_le_mul_of_nonneg_left (ih 2 x (m + 1) st (up i)) h1.le
    have hd : (if m ≠ 0 then R.s * (1 - R.q i) * mass R T 3 x (m - 1) st (down i) else 0)
        ≤ if m ≠ 0 then R.s * (1 - R.q i) * bound R 3 x (m - 1) st (down i) else 0 := by
      split
      · exact mul_le_mul_of_nonneg_left (ih _ _ _ _ _) (by positivity)
      · exact le_rfl
    cases x with
    | nil =>
      rw [mass_a_none R T p [] (by simp), mass_b_none R T p [] (by simp)]
      change _ ≤ R.q i * 1 at hc
      change _ ≤ (1 : ℝ)
      have : (if m ≠ 0 then R.s * (1 - R.q i) * bound R 3 [] (m - 1) st (down i) else 0) ≤ R.s * (1 - R.q i) := by
        split
        · change R.s * (1 - R.q i) * 1 ≤ _
          rw [mul_one]
        · positivity
      nlinarith
    | cons e x =>
      rcases fin2_cases e with rfl | rfl
      · -- the next letter of the first row is an opening
        rw [mass_a, mass_b_none R T p (0 :: x) (by simp)]
        have hb := bdd_run_one R x st
        have hmid : R.q i * bound R 2 (0 :: x) (m + 1) st (up i)
            + (if m ≠ 0 then R.s * (1 - R.q i) * bound R 3 (0 :: x) (m - 1) st (down i) else 0)
            = R.s * tokenVal R (fun m' j => run R x (fun _ _ _ => 1) 0 (m' :: st) j) m i := by
          have b2 : ∀ n j, bound R 2 (0 :: x) n st j
              = R.s * tokenVal R (fun m' j => run R x (fun _ _ _ => 1) 0 (m' :: st) j) n j := fun n j => by
            simp [bound]
          have b3 : ∀ n j, bound R 3 (0 :: x) n st j
              = gapVal R (fun m' j => run R x (fun _ _ _ => 1) 0 (m' :: st) j) n j := fun n j => by
            simp [bound, run_open, push]
          rw [b2, b3]
          rcases enat_cases m with rfl | ⟨k, rfl⟩
          · rw [tokenVal_zero R hb]
            simp
            ring
          · rw [ite_eq_left (enat_succ_ne k), enat_pred, tokenVal_succ R hb k i]
            ring
        have ha := mul_le_mul_of_nonneg_left (ih 0 x 0 (m :: st) i) h4.le
        rw [bound_row R 0 (by decide) (by decide)] at ha
        by_cases hp : p = 2
        · rw [ite_eq_right (not_not.2 hp)]
          have : bound R p (0 :: x) m st i
              = R.s * tokenVal R (fun m' j => run R x (fun _ _ _ => 1) 0 (m' :: st) j) m i := by simp [bound, hp]
          rw [this]
          linarith
        · rw [ite_eq_left hp]
          have : bound R p (0 :: x) m st i = R.α * run R x (fun _ _ _ => 1) 0 (m :: st) i
              + R.s * tokenVal R (fun m' j => run R x (fun _ _ _ => 1) 0 (m' :: st) j) m i := by
            simp [bound, hp, run_open, push, gapVal]
          rw [this]
          linarith
      · -- the next letter of the first row is a closing
        rw [mass_a_none R T p (1 :: x) (by simp)]
        have b2 : ∀ n j, bound R 2 (1 :: x) n st j = 0 := fun n j => by simp [bound]
        have b3 : ∀ n j, bound R 3 (1 :: x) n st j = 0 := fun n j => by simp [bound]
        rw [b2] at hc
        simp only [b3, mul_zero, ite_self] at hd
        by_cases hp : p = 2 ∨ p = 3
        · rw [mass_b_none R T p (1 :: x) (by tauto)]
          have := bound_nonneg R p (1 :: x) m st i
          linarith
        · rw [not_or] at hp
          rw [mass_b R T p hp.1 hp.2, bound_row R p hp.1 hp.2, run_close]
          have : pop (mass R T 1 x) m st i ≤ pop (run R x fun _ _ _ => 1) m st i := by
            cases st with
            | nil =>
              have := ih 1 x m [] i
              rwa [bound_row R 1 (by decide) (by decide)] at this
            | cons n st =>
              have := ih 1 x (m + n) st i
              rwa [bound_row R 1 (by decide) (by decide)] at this
          linarith

theorem weight_nonneg (z : List (Fin 4)) : ∀ i, 0 ≤ weight R i z := by
  induction z with
  | nil => intro i; exact zero_le_one
  | cons e z ih =>
    intro i
    have h1 := R.q_pos i
    have h2 := cl_pos R i
    have h3 := R.s_pos
    have h4 := α_pos R
    unfold weight
    split_ifs
    · exact mul_nonneg h4.le (ih i)
    · exact ih i
    · exact mul_nonneg h1.le (ih _)
    · exact mul_nonneg (mul_pos h3 h2).le (ih _)

/-- Survival through the first row `x`. Every first row is covered, also with unmatched signs. -/
theorem legal_sum_le (T : ℕ) (x : List (Fin 2)) :
    ∑ z : Fin T → Fin 4, (if Legal (List.ofFn z) ∧ rowOne (List.ofFn z) = x then weight R 0 (List.ofFn z) else 0)
      ≤ run R x (fun _ _ _ => 1) ⊤ [] 0 := by
  refine le_trans (sum_le_sum fun z _ => ?_)
    ((mass_le R T 1 x ⊤ [] 0).trans (le_of_eq (bound_row R 1 (by decide) (by decide) x ⊤ [] 0)))
  by_cases h : Legal (List.ofFn z) ∧ rowOne (List.ofFn z) = x
  · have hf : Fits 1 ⊤ [] (List.ofFn z) := fits_of_legal _ [] 1 ⊤ [] (by decide) rfl (by simpa using h.1)
    rw [ite_eq_left h, ite_eq_left ⟨hf, h.2⟩]
  · rw [ite_eq_right h]
    split
    · exact weight_nonneg R _ 0
    · exact le_rfl

end Growth1324.Upper.Survival
