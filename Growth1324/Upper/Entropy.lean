module

public import Growth1324.Forest.StationaryLower
public import Growth1324.Upper.Reader

@[expose] public section

/-! # The entropy step

`entropyStep` proves the statement `EntropyStep`. A reader pays a price at every opening of a row.
Let `u`, `t` and `C` be positive. Suppose that for every length and every first row, also with unmatched signs,
the legal words of this length with this first row have a total weight of at most `C` times the price of the row.
Suppose also that the reader has a positive potential with the two state inequalities in `EntropyStep`.
Then `L ≤ 1 / (α s u t)`. The lemmas are in the namespace `Growth1324.Upper.Entropy`.

1. A word of positive probability under a law of `RowLaw.domain` is legal: `legal_of_pos`.
2. The weight of a word is at least a constant times `α ^ #a * u ^ #c * (s t) ^ #d` times the price of its second row:
   `weight_lower`.
3. The entropy of a word given its first row is at most the mean loss against these weights: `entropy_given_le`.
4. The logarithm of a price is a sum over windows of 19 letters, up to a constant: `log_price_window`. The mean window
   counts of the two rows agree up to a constant, so the mean log price of the first row exceeds that of the second by
   at most a constant: `price_gap`.
5. Division by the length gives the bound for the score of every matching law: `score_le`.

This file has no line `module`, because it imports the modules of the entropy formula, which have none. -/

noncomputable section
open Finset
open scoped Classical

namespace Growth1324.Upper

variable (R : Reader)

/-- The entropy step. -/
def EntropyStep : Prop :=
  ∀ (R : Reader) (h : Mask → ℝ) (u t C : ℝ), (∀ i, 0 < h i) → 0 < u → 0 < t → 0 < C →
    (∀ i, u * R.r i * h (up i) ≤ R.q i * h i) → (∀ i, t * h (down i) ≤ (1 - R.q i) * h i) →
    SurvivalBound R C → Growth1324.Forest.Strip.L ≤ 1 / (R.α * R.s * u * t)

namespace Entropy

open Growth1324.Forest.RowLaw Growth1324.Forest.ProjectedEntropy
open Growth1324.Forest.Entropy (H_eq H_le_cross push push_nonneg sum_push le_push mass_push)

/-! ## 1. Words of positive probability are legal -/

theorem letter_cases (e : Fin 4) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by
  fin_cases e <;> simp

theorem sum_take (f : Fin 4 → ℤ) (w : List (Fin 4)) (k : ℕ) :
    ∑ j : Fin w.length, (if j.val < k then f (w.get j) else 0) = ((w.take k).map f).sum := by
  induction w generalizing k with
  | nil => simp
  | cons e w ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.take_succ_cons, List.map_cons, List.sum_cons, ← ih k]
      refine (Fin.sum_univ_succ (n := w.length) _).trans ?_
      simp

theorem sum_earlierStep (w : List (Fin 4)) :
    (w.map earlierStep).sum = (w.count 0 : ℤ) - w.count 1 := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [List.map_cons, List.sum_cons, ih]
    rcases letter_cases e with rfl | rfl | rfl | rfl <;> simp [earlierStep] <;> ring

theorem sum_laterStep (w : List (Fin 4)) :
    (w.map laterStep).sum = (w.count 2 : ℤ) - w.count 3 := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [List.map_cons, List.sum_cons, ih]
    rcases letter_cases e with rfl | rfl | rfl | rfl <;> simp [laterStep] <;> ring

/-- The forbidden words are among the words that the laws of `RowLaw.domain` exclude. -/
theorem forbidden_excluded {w : List (Fin 4)} (bad : Forbidden w) :
    badPair (fun j : Fin w.length => w.get j) ∨ witness (fun j : Fin w.length => w.get j) := by
  rcases bad with rfl | rfl | rfl | ⟨first, stays, falls⟩
  · exact .inl ⟨rfl, by decide, by decide⟩
  · exact .inl ⟨rfl, by decide, by decide⟩
  · exact .inl ⟨rfl, by decide, by decide⟩
  refine .inr ⟨?_, fun j => ?_, ?_⟩
  · cases w with
    | nil => simp at first
    | cons e w => exact ⟨Nat.succ_pos _, by simpa using first⟩
  · have hi : Iic j = univ.filter (fun k : Fin w.length => k.val < j.val + 1) := by
      ext k
      rw [mem_Iic, mem_filter]
      exact ⟨fun h => ⟨mem_univ _, Nat.lt_succ_of_le h⟩, fun h => Nat.le_of_lt_succ h.2⟩
    rw [hi, sum_filter, sum_take earlierStep w (j.val + 1), sum_earlierStep]
    have ne : w.take (j.val + 1) ≠ [] := by
      have := j.isLt
      intro e
      have hl := congrArg List.length e
      simp only [List.length_take, List.length_nil] at hl
      omega
    have := stays _ (List.take_prefix (j.val + 1) w) ne
    omega
  · have h := sum_take laterStep w w.length
    simp only [Fin.is_lt, ite_true, List.take_length, sum_laterStep] at h
    rw [h]
    omega

theorem legal_of_pos (P : domain) {T : ℕ} (z : Word 4 T) (hz : 0 < prob P.val z) :
    Legal (List.ofFn z) := by
  rintro w ⟨l, r, e⟩ bad
  have zero := forbidden_translate P _ (forbidden_excluded bad) l.length
  have hl := congrArg List.length e
  rw [List.length_append, List.length_append, List.length_ofFn] at hl
  have sub : cyl z ⊆ shift l.length ⁻¹' cyl (fun j : Fin w.length => w.get j) := by
    intro x hx
    change pref T x = z at hx
    change pref w.length (shift l.length x) = fun j : Fin w.length => w.get j
    funext j
    have hj : l.length + j.val < T := by omega
    have at_j : (l ++ w ++ r)[l.length + j.val]? = (List.ofFn z)[l.length + j.val]? := by rw [e]
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left j.isLt, List.getElem?_eq_getElem j.isLt,
      List.getElem?_eq_getElem (by simpa using hj)] at at_j
    have hw := Option.some.inj at_j
    rw [List.getElem_ofFn, ← hx] at hw
    exact hw.symm
  have le : prob P.val z ≤ mass P.val (shift l.length ⁻¹' cyl (fun j : Fin w.length => w.get j)) :=
    MeasureTheory.measureReal_mono sub
  exact absurd (hz.trans_le (le.trans_eq zero)) (lt_irrefl 0)

/-! ## 2. The weight of a word -/

theorem α_pos : 0 < R.α := sub_pos.mpr R.s_lt

theorem price_pos (i : Mask) (w : List (Fin 2)) : 0 < price R i w := by
  induction w generalizing i with
  | nil => exact one_pos
  | cons e w ih =>
    unfold price
    split
    · exact mul_pos (R.r_pos i) (ih _)
    · exact ih _

theorem weight_pos (i : Mask) (z : List (Fin 4)) : 0 < weight R i z := by
  induction z generalizing i with
  | nil => exact one_pos
  | cons e z ih =>
    unfold weight
    split_ifs
    · exact mul_pos (α_pos R) (ih _)
    · exact ih _
    · exact mul_pos (R.q_pos i) (ih _)
    · exact mul_pos (mul_pos R.s_pos (sub_pos.mpr (R.q_lt i))) (ih _)

def rowTwo (z : List (Fin 4)) : List (Fin 2) :=
  z.filterMap fun e => if e = 2 then some 0 else if e = 3 then some 1 else none

/-- A potential h with the two inequalities of the entropy step turns the reader's choices into the prices of the
second row. -/
theorem weight_lower {h : Mask → ℝ} {u t m : ℝ} (hu : 0 < u) (ht : 0 < t) (hm : ∀ i, m ≤ h i)
    (opens : ∀ i, u * R.r i * h (up i) ≤ R.q i * h i) (closes : ∀ i, t * h (down i) ≤ (1 - R.q i) * h i)
    (z : List (Fin 4)) (i : Mask) :
    m * (R.α ^ z.count 0 * u ^ z.count 2 * (R.s * t) ^ z.count 3 * price R i (rowTwo z)) ≤
      weight R i z * h i := by
  induction z generalizing i with
  | nil => simpa [rowTwo, price, weight] using hm i
  | cons e z ih =>
    rcases letter_cases e with rfl | rfl | rfl | rfl
    · have step := mul_le_mul_of_nonneg_left (ih i) (α_pos R).le
      have hr : rowTwo (0 :: z) = rowTwo z := by simp [rowTwo]
      have hw : weight R i (0 :: z) = R.α * weight R i z := by simp [weight]
      rw [hr, hw]
      simp only [List.count_cons, beq_iff_eq, Fin.reduceEq, ite_true, ite_false, add_zero, pow_succ]
      calc
        _ = R.α * (m * (R.α ^ z.count 0 * u ^ z.count 2 * (R.s * t) ^ z.count 3 * price R i (rowTwo z))) := by ring
        _ ≤ _ := step
        _ = _ := by ring
    · have hr : rowTwo (1 :: z) = rowTwo z := by simp [rowTwo]
      have hw : weight R i (1 :: z) = weight R i z := by simp [weight]
      rw [hr, hw]
      simpa only [List.count_cons, beq_iff_eq, Fin.reduceEq, ite_false, add_zero] using ih i
    · have hr : rowTwo (2 :: z) = 0 :: rowTwo z := by simp [rowTwo]
      have hw : weight R i (2 :: z) = R.q i * weight R (up i) z := by simp [weight]
      have hp : price R i (0 :: rowTwo z) = R.r i * price R (up i) (rowTwo z) := by simp [price]
      rw [hr, hw, hp]
      simp only [List.count_cons, beq_iff_eq, Fin.reduceEq, ite_true, ite_false, add_zero, pow_succ]
      calc
        _ = u * R.r i * (m * (R.α ^ z.count 0 * u ^ z.count 2 * (R.s * t) ^ z.count 3 *
              price R (up i) (rowTwo z))) := by ring
        _ ≤ u * R.r i * (weight R (up i) z * h (up i)) :=
          mul_le_mul_of_nonneg_left (ih _) (mul_pos hu (R.r_pos i)).le
        _ = weight R (up i) z * (u * R.r i * h (up i)) := by ring
        _ ≤ weight R (up i) z * (R.q i * h i) := mul_le_mul_of_nonneg_left (opens i) (weight_pos R _ _).le
        _ = _ := by ring
    · have hr : rowTwo (3 :: z) = 1 :: rowTwo z := by simp [rowTwo]
      have hw : weight R i (3 :: z) = R.s * (1 - R.q i) * weight R (down i) z := by simp [weight]
      have hp : price R i (1 :: rowTwo z) = price R (down i) (rowTwo z) := by simp [price]
      rw [hr, hw, hp]
      simp only [List.count_cons, beq_iff_eq, Fin.reduceEq, ite_true, ite_false, add_zero, pow_succ]
      calc
        _ = R.s * t * (m * (R.α ^ z.count 0 * u ^ z.count 2 * (R.s * t) ^ z.count 3 *
              price R (down i) (rowTwo z))) := by ring
        _ ≤ R.s * t * (weight R (down i) z * h (down i)) :=
          mul_le_mul_of_nonneg_left (ih _) (mul_pos R.s_pos ht).le
        _ = R.s * weight R (down i) z * (t * h (down i)) := by ring
        _ ≤ R.s * weight R (down i) z * ((1 - R.q i) * h i) :=
          mul_le_mul_of_nonneg_left (closes i) (mul_pos R.s_pos (weight_pos R _ _)).le
        _ = _ := by ring

/-! ## 3. Entropy given the first row -/

theorem entropy_given_le {A B : Type} [Fintype A] [Fintype B] (f : A → B) {p w : A → ℝ} {S : B → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1) (hw : ∀ a, 0 ≤ w a) (hS : ∀ b, 0 < S b)
    (total : ∀ b, push f w b ≤ S b) (supp : ∀ a, 0 < p a → 0 < w a) :
    Forest.Entropy.H p - Forest.Entropy.H (push f p) ≤ ∑ a, p a * (Real.log (S (f a)) - Real.log (w a)) := by
  let q (a : A) : ℝ := w a * (push f p (f a) / S (f a))
  have hq (a : A) : 0 ≤ q a := mul_nonneg (hw a) (div_nonneg (push_nonneg f hp _) (hS _).le)
  have mass : ∑ a, q a ≤ 1 := by
    rw [← sum_push f w (fun b => push f p b / S b), ← hm, ← mass_push f p]
    refine sum_le_sum fun b _ => ?_
    rw [← mul_div_assoc, div_le_iff₀ (hS b), mul_comm]
    exact mul_le_mul_of_nonneg_left (total b) (push_nonneg f hp b)
  have pos (a : A) (ha : 0 < p a) : 0 < push f p (f a) := ha.trans_le (le_push f hp a)
  have cross := H_le_cross hp hm hq mass
    (fun a ha => mul_pos (supp a ha) (div_pos (pos a ha) (hS _)))
  have image : Forest.Entropy.H (push f p) = ∑ a, p a * -Real.log (push f p (f a)) := by
    rw [H_eq, sum_push f p (fun b => Real.log (push f p b))]
    simp only [mul_neg, sum_neg_distrib]
  rw [image, sub_le_iff_le_add, ← sum_add_distrib]
  refine cross.trans_eq (sum_congr rfl fun a _ => ?_)
  rcases (hp a).eq_or_lt with e | e
  · simp [← e]
  simp only [q]
  rw [Real.log_mul (supp a e).ne' (div_pos (pos a e) (hS _)).ne', Real.log_div (pos a e).ne' (hS _).ne']
  ring

/-! ## 4. The price as a sum over windows -/

/-- The mask after a row. -/
def run : Mask → List (Fin 2) → Mask
  | i, [] => i
  | i, e :: w => run (if e = 0 then up i else down i) w

theorem run_append (i : Mask) (v w : List (Fin 2)) : run i (v ++ w) = run (run i v) w := by
  induction v generalizing i with
  | nil => rfl
  | cons e v ih => exact ih _

def ones (i : Mask) : ℕ := ((List.range 9).filter fun k => i.val.testBit k).length

theorem ones_zero : ones 0 = 0 := by decide +kernel
theorem ones_up : ∀ i, ones (up i) ≤ ones i + 1 := by decide +kernel
theorem ones_down : ∀ i, i ≠ 0 → ones (down i) + 1 ≤ ones i := by decide +kernel
theorem down_zero : down 0 = 0 := by decide

theorem up_mod : ∀ (p : Fin 9) (i j : Mask), i.val % 2 ^ p.val = j.val →
    (up i).val % 2 ^ (p.val + 1) = (up j).val := by
  intro p i j e
  have hi := i.isLt
  unfold up
  fin_cases p <;> simp at e ⊢ <;> omega

theorem down_mod_zero : ∀ (p : Fin 9) (i : Mask), i.val % 2 ^ p.val = 0 →
    (down i).val % 2 ^ (p.val + 1) = 0 := by decide +kernel

theorem down_mod : ∀ (p : Fin 10) (i : Mask), i.val % 2 ^ p.val ≠ 0 →
    (down i).val % 2 ^ p.val = (i.val % 2 ^ p.val) &&& (i.val % 2 ^ p.val - 1) := by decide +kernel

/-- Two masks that agree in the lowest p bits, the second with no other bit, become equal. An opening moves the
difference one place up. A closing removes a common bit, or else the lowest bit of the difference. -/
theorem run_merge (w : List (Fin 2)) (p : ℕ) (hp : p ≤ 9) (i j : Mask) (e : i.val % 2 ^ p = j.val)
    (long : 2 * (9 - p) + ones j ≤ w.length) : run i w = run j w := by
  induction w generalizing p i j with
  | nil =>
    have h9 : p = 9 := by
      simp only [List.length_nil] at long
      omega
    subst h9
    have hi := i.isLt
    have : i = j := Fin.ext (by rw [← e]; exact (Nat.mod_eq_of_lt hi).symm)
    rw [this]
  | cons a w ih =>
    simp only [List.length_cons] at long
    rcases hp.eq_or_lt with h9 | h9
    · subst h9
      have : i = j := Fin.ext (by rw [← e]; exact (Nat.mod_eq_of_lt i.isLt).symm)
      rw [this]
    unfold run
    by_cases ha : a = 0
    · rw [ite_eq_left ha, ite_eq_left ha]
      have := ones_up j
      exact ih (p + 1) h9 _ _ (up_mod ⟨p, h9⟩ i j e) (by omega)
    · rw [ite_eq_right ha, ite_eq_right ha]
      by_cases hj : j = 0
      · subst hj
        rw [down_zero]
        rw [ones_zero] at long
        exact ih (p + 1) h9 _ _ (down_mod_zero ⟨p, h9⟩ i e) (by rw [ones_zero]; omega)
      · have h0 : i.val % 2 ^ p ≠ 0 := fun h => hj (Fin.ext (e.symm.trans h))
        have := ones_down j hj
        refine ih p hp _ _ ?_ (by omega)
        rw [down_mod ⟨p, by omega⟩ i h0, e]
        rfl

/-- After 18 letters the mask doesn't depend on the mask before them. -/
theorem run_forget (i : Mask) {w : List (Fin 2)} (hw : 18 ≤ w.length) : run i w = run 0 w :=
  run_merge w 0 (Nat.zero_le 9) i 0 (Nat.mod_one _) (by rw [ones_zero]; omega)

/-- The logarithm of the price of one letter. -/
def fee (i : Mask) (e : Fin 2) : ℝ := if e = 0 then Real.log (R.r i) else 0

theorem fee_nonpos (i : Mask) (e : Fin 2) : fee R i e ≤ 0 := by
  unfold fee
  split
  · exact Real.log_nonpos (R.r_pos i).le (R.r_le i)
  · exact le_rfl

theorem fee_bound : ∃ B, 0 ≤ B ∧ ∀ i e, -B ≤ fee R i e := by
  have hn (i : Mask) : 0 ≤ -Real.log (R.r i) :=
    neg_nonneg.mpr (Real.log_nonpos (R.r_pos i).le (R.r_le i))
  refine ⟨∑ i, -Real.log (R.r i), sum_nonneg fun i _ => hn i, fun i e => ?_⟩
  unfold fee
  split
  · have := single_le_sum (fun i _ => hn i) (mem_univ i)
    linarith
  · exact neg_nonpos.mpr (sum_nonneg fun i _ => hn i)

theorem log_price_snoc (i : Mask) (w : List (Fin 2)) (e : Fin 2) :
    Real.log (price R i (w ++ [e])) = Real.log (price R i w) + fee R (run i w) e := by
  induction w generalizing i with
  | nil =>
    by_cases he : e = 0 <;> simp [price, run, fee, he]
  | cons a w ih =>
    by_cases ha : a = 0
    · have h1 (v) : price R i (a :: v) = R.r i * price R (up i) v := by simp [price, ha]
      have h2 : run i (a :: w) = run (up i) w := by simp [run, ha]
      rw [List.cons_append, h1, h1, h2, Real.log_mul (R.r_pos i).ne' (price_pos R _ _).ne',
        Real.log_mul (R.r_pos i).ne' (price_pos R _ _).ne', ih, add_assoc]
    · have h1 (v) : price R i (a :: v) = price R (down i) v := by simp [price, ha]
      have h2 : run i (a :: w) = run (down i) w := by simp [run, ha]
      rw [List.cons_append, h1, h1, h2, ih]

theorem ofFn_pref_add {k : ℕ} (x : W k) (m n : ℕ) :
    List.ofFn (pref (m + n) x) = List.ofFn (pref m x) ++ List.ofFn (pref n (shift m x)) := by
  rw [List.ofFn_add]
  rfl

theorem ofFn_pref_succ {k : ℕ} (x : W k) (m : ℕ) :
    List.ofFn (pref (m + 1) x) = List.ofFn (pref m x) ++ [x m] := by
  rw [ofFn_pref_add]
  simp [pref, shift]

theorem log_price_sum (y : W 2) (m : ℕ) :
    Real.log (price R 0 (List.ofFn (pref m y))) =
      ∑ j ∈ range m, fee R (run 0 (List.ofFn (pref j y))) (y j) := by
  induction m with
  | zero => simp [price]
  | succ m ih => rw [ofFn_pref_succ, log_price_snoc, ih, sum_range_succ]

/-- The logarithm of the price of the last of 19 letters. The first 18 determine the mask before it. -/
def windowFee (w : Word 2 19) : ℝ :=
  fee R (run 0 (List.ofFn fun j : Fin 18 => w j.castSucc)) (w (Fin.last 18))

theorem fee_window (y : W 2) (l : ℕ) :
    fee R (run 0 (List.ofFn (pref (18 + l) y))) (y (18 + l)) = windowFee R (win 19 y l) := by
  have hr : run 0 (List.ofFn (pref (18 + l) y)) = run 0 (List.ofFn (pref 18 (shift l y))) := by
    rw [Nat.add_comm, ofFn_pref_add, run_append]
    exact run_forget _ (by simp)
  rw [hr, Nat.add_comm]
  rfl

theorem log_price_window {B : ℝ} (hB : ∀ i e, -B ≤ fee R i e) (h0 : 0 ≤ B) (y : W 2) (m : ℕ) :
    Real.log (price R 0 (List.ofFn (pref m y))) ≤ ∑ l ∈ range (m - 18), windowFee R (win 19 y l) ∧
    ∑ l ∈ range (m - 18), windowFee R (win 19 y l) - 18 * B ≤
      Real.log (price R 0 (List.ofFn (pref m y))) := by
  have lower (n : ℕ) : -(n * B) ≤ ∑ j ∈ range n, fee R (run 0 (List.ofFn (pref j y))) (y j) := by
    have := sum_le_sum (s := range n) fun j _ => hB (run 0 (List.ofFn (pref j y))) (y j)
    simpa using this
  have upper (n : ℕ) : ∑ j ∈ range n, fee R (run 0 (List.ofFn (pref j y))) (y j) ≤ 0 :=
    sum_nonpos fun j _ => fee_nonpos R _ _
  rw [log_price_sum]
  rcases le_total m 18 with le | le
  · rw [Nat.sub_eq_zero_of_le le, range_zero, sum_empty]
    refine ⟨upper m, ?_⟩
    have hm : (m : ℝ) * B ≤ 18 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast le) h0
    linarith [lower m]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_sub_cancel_left, sum_range_add]
    simp only [fee_window]
    have := lower 18
    push_cast at this
    constructor <;> linarith [upper 18]

/-- The letters of a row are the letters that `delete` keeps. -/
theorem row_letters (i : Fin 2) (x : W 4) (n : ℕ) :
    (List.ofFn (pref n x)).filterMap (fun e => if row e = i then some (sign e) else none) =
      List.ofFn (pref (rank i x n) (stream i x)) := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    rw [ofFn_pref_succ, List.filterMap_append, ih, rank_succ]
    by_cases e : row (x n) = i
    · rw [ite_eq_left e, ofFn_pref_succ, stream_at i x e]
      simp [e]
    · rw [ite_eq_right e, Nat.add_zero]
      simp [e]

theorem rowOne_letters {T : ℕ} (z : Word 4 T) : rowOne (List.ofFn z) = List.ofFn (delete 0 z).2 := by
  have h := row_letters 0 (pad z) T
  rw [pad_pref] at h
  refine Eq.trans ?_ h
  unfold rowOne
  congr 1
  funext e
  rcases letter_cases e with rfl | rfl | rfl | rfl <;> simp [row, sign]

theorem rowTwo_letters {T : ℕ} (z : Word 4 T) : rowTwo (List.ofFn z) = List.ofFn (delete 1 z).2 := by
  have h := row_letters 1 (pad z) T
  rw [pad_pref] at h
  refine Eq.trans ?_ h
  unfold rowTwo
  congr 1
  funext e
  rcases letter_cases e with rfl | rfl | rfl | rfl <;> simp [row, sign]

/-- The logarithm of the price of a projected row, up to a constant, is a sum over its windows. -/
theorem log_price_occ {B : ℝ} (hB : ∀ i e, -B ≤ fee R i e) (h0 : 0 ≤ B) {T : ℕ} (a : Projected T) :
    Real.log (price R 0 (List.ofFn a.2)) ≤ ∑ w, occ a w * windowFee R w ∧
    ∑ w, occ a w * windowFee R w - 18 * B ≤ Real.log (price R 0 (List.ofFn a.2)) := by
  have h := log_price_window R hB h0 (pad a.2) a.1.val
  rw [pad_pref] at h
  unfold occ
  rw [tally_cost]
  exact h

theorem mean_occ (P : Law 4) (i : Fin 2) (T : ℕ) (g : Word 2 19 → ℝ) :
    ∑ z, table P T z * ∑ w, occ (delete i z) w * g w = ∑ w, expected P i T w * g w := by
  simp_rw [expected_sum, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun z _ => (mul_assoc _ _ _).symm

/-- For a matching law and any length `T`, the expected log price of the first row minus the expected log price of the
second row is at most `36 * B`, where `B ≥ 0` and every letter fee is at least `-B`. -/
theorem price_gap {P : domain} (hP : P ∈ matching) {B : ℝ} (hB : ∀ i e, -B ≤ fee R i e) (h0 : 0 ≤ B) (T : ℕ) :
    ∑ z, table P.val T z * (Real.log (price R 0 (rowOne (List.ofFn z))) -
      Real.log (price R 0 (rowTwo (List.ofFn z)))) ≤ 36 * B := by
  let G (i : Fin 2) : ℝ := ∑ w, expected P.val i T w * windowFee R w
  have rows : ∑ z, table P.val T z * (Real.log (price R 0 (rowOne (List.ofFn z))) -
      Real.log (price R 0 (rowTwo (List.ofFn z)))) ≤ G 0 - G 1 + 18 * B := by
    have e : G 0 - G 1 + 18 * B = ∑ z, table P.val T z * (∑ w, occ (delete 0 z) w * windowFee R w -
        (∑ w, occ (delete 1 z) w * windowFee R w - 18 * B)) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, total, mean_occ, G]
      ring
    rw [e]
    refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (nonneg P.val z)
    rw [rowOne_letters, rowTwo_letters]
    exact sub_le_sub (log_price_occ R hB h0 _).1 (log_price_occ R hB h0 _).2
  obtain ⟨e₀, n₀, s₀, h₀⟩ := occurrence_bound 0 T (toUniform P) 19
  obtain ⟨e₁, n₁, _, h₁⟩ := occurrence_bound 1 T (toUniform P) 19
  have windows : G 0 - G 1 ≤ 18 * B := by
    have le : G 0 - G 1 ≤ ∑ w, e₀ w * B := by
      unfold G
      rw [← sum_sub_distrib]
      refine sum_le_sum fun w _ => ?_
      have eq₀ : expected P.val 0 T w = T / 2 * prob (Q P.val 0) w - e₀ w := h₀ w
      have eq₁ : expected P.val 1 T w = T / 2 * prob (Q P.val 1) w - e₁ w := h₁ w
      have same : prob (Q P.val 0) w = prob (Q P.val 1) w := hP 19 w
      have a₀ := mul_le_mul_of_nonneg_left (hB (run 0 (List.ofFn fun j : Fin 18 => w j.castSucc))
        (w (Fin.last 18))) (n₀ w)
      have a₁ := mul_nonpos_of_nonneg_of_nonpos (n₁ w) (fee_nonpos R
        (run 0 (List.ofFn fun j : Fin 18 => w j.castSucc)) (w (Fin.last 18)))
      rw [eq₀, eq₁, same]
      unfold windowFee
      linarith
    refine le.trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right (s₀.trans_eq ?_) h0
    norm_num
  linarith

/-! ## 5. The score of a matching law -/

theorem count_ofFn {T : ℕ} (z : Word 4 T) (e : Fin 4) :
    ((List.ofFn z).count e : ℝ) = ∑ j, if z j = e then 1 else 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, Nat.cast_add, ih, add_comm]
    simp

theorem mean_letter (P : domain) {T : ℕ} (j : Fin T) (e : Fin 4) :
    ∑ z, table P.val T z * (if z j = e then 1 else 0) = 1 / 4 := by
  have h := shifted P.property.1 (fun z : Word 4 T => fun _ : Fin 1 => z j) j.val
    (fun x => by funext i; simp [pref, shift]) (fun v => if v 0 = e then (1 : ℝ) else 0)
  refine h.trans ?_
  have hm := pref_mean P.val (fun v : Word 4 1 => if v 0 = e then (1 : ℝ) else 0)
  change ∑ w, prob P.val w * _ = _
  rw [← hm, ← P.property.2.1 e]
  have hi : (fun x : W 4 => if pref 1 x 0 = e then (1 : ℝ) else 0) = (initialLetter e).indicator fun _ => 1 := by
    funext x
    by_cases hx : x 0 = e <;> simp [pref, initialLetter, Set.indicator, hx]
  rw [hi, MeasureTheory.integral_indicator_const _ (clopen_letter e).2.measurableSet, smul_eq_mul, mul_one]
  rfl

theorem mean_count (P : domain) (T : ℕ) (e : Fin 4) :
    ∑ z, table P.val T z * ((List.ofFn z).count e : ℝ) = T / 4 := by
  simp_rw [count_ofFn, mul_sum]
  rw [sum_comm]
  simp_rw [mean_letter]
  simp [div_eq_mul_inv]

/-- The entropy of T letters given the first row grows at most by the logarithm of `1 / (α s u t)` for every four
letters. -/
theorem residual_le {h : Mask → ℝ} {u t C : ℝ} (hh : ∀ i, 0 < h i) (hu : 0 < u) (ht : 0 < t) (hC : 0 < C)
    (opens : ∀ i, u * R.r i * h (up i) ≤ R.q i * h i) (closes : ∀ i, t * h (down i) ≤ (1 - R.q i) * h i)
    (survival : SurvivalBound R C) {P : domain} (hP : P ∈ matching) :
    ∃ K, ∀ T : ℕ, residual P.val 0 T ≤ K + T / 4 * Real.log (1 / (R.α * R.s * u * t)) := by
  obtain ⟨B, h0, hB⟩ := fee_bound R
  obtain ⟨i₀, hmin⟩ := Finite.exists_min h
  have ha := α_pos R
  have hs := R.s_pos
  refine ⟨Real.log C - Real.log (h i₀) + Real.log (h 0) + 36 * B, fun T => ?_⟩
  let x (z : Word 4 T) : ℝ := Real.log (price R 0 (rowOne (List.ofFn z)))
  let y (z : Word 4 T) : ℝ := Real.log (price R 0 (rowTwo (List.ofFn z)))
  let w (z : Word 4 T) : ℝ := if Legal (List.ofFn z) then weight R 0 (List.ofFn z) else 0
  let S (a : Projected T) : ℝ := C * price R 0 (List.ofFn a.2)
  have hw (z : Word 4 T) : 0 ≤ w z := by
    unfold w
    split
    · exact (weight_pos R _ _).le
    · exact le_rfl
  have mass (a : Projected T) : push (delete 0) w a ≤ S a := by
    refine le_trans (sum_le_sum fun z _ => ?_) (survival T (List.ofFn a.2))
    by_cases e : delete 0 z = a
    · have hr : rowOne (List.ofFn z) = List.ofFn a.2 := by rw [rowOne_letters, e]
      rw [ite_eq_left e]
      simp only [w, hr, and_true]
      exact le_rfl
    · rw [ite_eq_right e]
      split
      · exact (weight_pos R _ _).le
      · exact le_rfl
  have supp (z : Word 4 T) (hz : 0 < table P.val T z) : w z = weight R 0 (List.ofFn z) :=
    ite_eq_left (legal_of_pos P z hz)
  have bound := entropy_given_le (delete 0) (nonneg P.val) (total P.val T) hw
    (fun a => mul_pos hC (price_pos R 0 (List.ofFn a.2))) mass
    (fun z hz => (supp z hz).symm ▸ weight_pos R _ _)
  have cost (z : Word 4 T) : table P.val T z * (Real.log (S (delete 0 z)) - Real.log (w z)) ≤
      table P.val T z * (Real.log C - Real.log (h i₀) + Real.log (h 0) + (x z - y z) -
        ((List.ofFn z).count 0 * Real.log R.α + (List.ofFn z).count 2 * Real.log u +
          (List.ofFn z).count 3 * Real.log (R.s * t))) := by
    rcases (nonneg P.val z).eq_or_lt with e | e
    · rw [← e, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ e.le
    have hx : Real.log (S (delete 0 z)) = Real.log C + x z := by
      unfold S x
      rw [← rowOne_letters, Real.log_mul hC.ne' (price_pos R _ _).ne']
    have low := weight_lower R hu ht hmin opens closes (List.ofFn z) 0
    have hst : 0 < R.s * t := mul_pos hs ht
    have h1 := pow_pos ha ((List.ofFn z).count 0)
    have h2 := pow_pos hu ((List.ofFn z).count 2)
    have h3 := pow_pos hst ((List.ofFn z).count 3)
    have h4 := price_pos R 0 (rowTwo (List.ofFn z))
    have low := Real.log_le_log (mul_pos (hh i₀) (mul_pos (mul_pos (mul_pos h1 h2) h3) h4)) low
    rw [Real.log_mul (hh i₀).ne' (mul_pos (mul_pos (mul_pos h1 h2) h3) h4).ne',
      Real.log_mul (mul_pos (mul_pos h1 h2) h3).ne' h4.ne', Real.log_mul (mul_pos h1 h2).ne' h3.ne',
      Real.log_mul h1.ne' h2.ne', Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_mul (weight_pos R _ _).ne' (hh 0).ne'] at low
    rw [hx, supp z e]
    change _ ≤ Real.log C - Real.log (h i₀) + Real.log (h 0) +
      (x z - Real.log (price R 0 (rowTwo (List.ofFn z)))) - _
    linarith
  have gap : ∑ z, table P.val T z * (x z - y z) ≤ 36 * B := price_gap R hP hB h0 T
  have split : ∑ z, table P.val T z * (Real.log C - Real.log (h i₀) + Real.log (h 0) + (x z - y z) -
        ((List.ofFn z).count 0 * Real.log R.α + (List.ofFn z).count 2 * Real.log u +
          (List.ofFn z).count 3 * Real.log (R.s * t))) =
      Real.log C - Real.log (h i₀) + Real.log (h 0) + ∑ z, table P.val T z * (x z - y z) -
        (T / 4 * Real.log R.α + T / 4 * Real.log u + T / 4 * Real.log (R.s * t)) := by
    have one : Real.log C - Real.log (h i₀) + Real.log (h 0) =
        ∑ z, table P.val T z * (Real.log C - Real.log (h i₀) + Real.log (h 0)) := by
      rw [← sum_mul, total, one_mul]
    have letter (e : Fin 4) (c : ℝ) : (T : ℝ) / 4 * c =
        ∑ z, table P.val T z * ((List.ofFn z).count e * c) := by
      rw [← mean_count P T e, sum_mul]
      exact sum_congr rfl fun z _ => mul_assoc _ _ _
    rw [letter 0, letter 2, letter 3]
    conv_rhs => rw [one]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    ring
  have rate : Real.log (1 / (R.α * R.s * u * t)) = -(Real.log R.α + Real.log u + Real.log (R.s * t)) := by
    rw [show R.α * R.s * u * t = R.α * u * (R.s * t) by ring, one_div, Real.log_inv,
      Real.log_mul (mul_pos ha hu).ne' (mul_pos hs ht).ne', Real.log_mul ha.ne' hu.ne']
  have eq : residual P.val 0 T =
      Forest.Entropy.H (table P.val T) - Forest.Entropy.H (push (delete 0) (table P.val T)) :=
    residual_eq 0 (toUniform P) T
  rw [eq, rate]
  refine bound.trans ((sum_le_sum fun z _ => cost z).trans ?_)
  rw [split]
  linarith

theorem score_le {h : Mask → ℝ} {u t C : ℝ} (hh : ∀ i, 0 < h i) (hu : 0 < u) (ht : 0 < t) (hC : 0 < C)
    (opens : ∀ i, u * R.r i * h (up i) ≤ R.q i * h i) (closes : ∀ i, t * h (down i) ≤ (1 - R.q i) * h i)
    (survival : SurvivalBound R C) {P : domain} (hP : P ∈ matching) :
    score P.val 0 ≤ Real.log (1 / (R.α * R.s * u * t)) := by
  obtain ⟨K, bound⟩ := residual_le R hh hu ht hC opens closes survival hP
  let κ := Real.log (1 / (R.α * R.s * u * t))
  have lim : Filter.Tendsto (fun T : ℕ => K / T + κ / 4) Filter.atTop (nhds (κ / 4)) := by
    simpa using (tendsto_natCast_atTop_atTop.const_div_atTop K).add_const (κ / 4)
  have le : difference P.val 0 ≤ κ / 4 := by
    refine le_of_tendsto_of_tendsto (residual_rate (toUniform P) 0) lim ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    have pos : (0 : ℝ) < T := by exact_mod_cast hT
    rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
    refine (bound T).trans_eq ?_
    unfold κ
    ring
  have eq : score P.val 0 = 4 * difference P.val 0 := by
    unfold score difference
    ring
  rw [eq]
  change _ ≤ κ
  linarith

end Entropy

/-- Let `u`, `t` and `C` be positive. Suppose a positive function `h` satisfies `u * R.r i * h (up i) ≤ R.q i * h i`
and `t * h (down i) ≤ (1 - R.q i) * h i` at every state `i`. If `SurvivalBound R C` holds, then
`L ≤ 1 / (R.α * R.s * u * t)`. -/
theorem entropyStep : EntropyStep := by
  intro R h u t C hh hu ht hC opens closes survival
  have pos : 0 < 1 / (R.α * R.s * u * t) :=
    one_div_pos.mpr (mul_pos (mul_pos (mul_pos (Entropy.α_pos R) R.s_pos) hu) ht)
  obtain ⟨P, hP, large⟩ := Growth1324.Forest.StationaryLower.exists_score_ge_log
  rcases le_or_gt Growth1324.Forest.Strip.L 0 with neg | hL
  · exact neg.trans pos.le
  · exact (Real.log_le_log_iff hL pos).mp (large.trans (Entropy.score_le R hh hu ht hC opens closes survival hP))

end Growth1324.Upper
