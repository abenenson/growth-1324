module

public import Growth1324.Upper.Equations.Gaps.Errors
public import Growth1324.Upper.Equations.Gaps.Trees
public import Growth1324.Upper.Equations.Stored
import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-! # The programs of the gaps, field by field

A long number has a field of 128 bits for each forest. This file says what the programs of the gaps do to the fields,
for `n` fields with the forests `G 0`, `G 1`, …

**No field borrows from the next one.** `fields_sub` says that a difference of long numbers is the difference field by
field if no field of the second number is larger. The programs subtract in four places, and each place has its own
proof of this condition. In `lowered` and in `larger` the first number has the guard digit `2^100` in every field, and
the fields of the second one are smaller. In the difference of the guard digits and their shifted copy the copy is
smaller. In `nextFunction` the maximum starts with the number 1. The values are at most `2^60` by the tests of the
ranges and of the rows.

`next_spec` says that the next function is `Columns.next`, and `tokens_spec` that the test of the tokens is the
equation `Columns.gapOf` at every site. -/

open Finset

namespace Growth1324.Upper.Gaps

/-! ## Operations on fields -/

theorem fields_sum {ι : Type*} (s : Finset ι) (w n : ℕ) (f : ι → ℕ → ℕ) :
    ∑ a ∈ s, fields w (f a) n = fields w (fun k => ∑ a ∈ s, f a k) n := by
  simp only [fields, sum_mul]
  exact sum_comm

/-- No field borrows from the next one. -/
theorem fields_sub {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ k < n, g k ≤ f k) :
    fields w f n - fields w g n = fields w (fun k => f k - g k) n := by
  refine Nat.sub_eq_of_eq_add ?_
  rw [fields_add]
  exact fields_congr fun k hk => (Nat.sub_add_cancel (h k hk)).symm

theorem round_fields {n d : ℕ} {f : ℕ → ℕ} (hd : d ≤ 60) (hf : ∀ k < n, f k < 2 ^ (64 + d)) :
    Table.roundDown (fields 128 (fun _ => 2 ^ 64 - 1) n) d (fields 128 f n) = fields 128 (fun k => f k / 2 ^ d) n := by
  change (fields 128 f n >>> d) &&& fields 128 (fun _ => 2 ^ 64 - 1) n = _
  have wide : 2 ^ (64 + d) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have room : (2 ^ 64 - 1) * 2 ^ d < 2 ^ 128 := by
    refine lt_of_lt_of_le ?_ wide
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right (by norm_num) (Nat.two_pow_pos d)
  rw [fields_shift_and d (fun k hk => (hf k hk).trans_le wide) fun _ _ => room]
  refine fields_congr fun k hk => ?_
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d), ← pow_add]
  exact hf k hk

/-- One part of a long number. -/
theorem part_fields {a n r : ℕ} {f : ℕ → ℕ} (hf : ∀ k < a + (n + r), f k < 2 ^ 64) :
    Table.roundDown (fields 128 (fun _ => 2 ^ 64 - 1) n) (128 * a) (fields 128 f (a + (n + r))) =
      fields 128 (fun k => f (a + k)) n := by
  have big : ∀ k < a + (n + r), f k < 2 ^ 128 := fun k hk => (hf k hk).trans (by norm_num)
  change (fields 128 f (a + (n + r)) >>> (128 * a)) &&& fields 128 (fun _ => 2 ^ 64 - 1) n = _
  have mask : fields 128 (fun _ => 2 ^ 64 - 1) n = fields 128 (fun k => if k < n then 2 ^ 64 - 1 else 0) (n + r) := by
    rw [fields_extend r fun k hk _ => ite_eq_right (not_lt.2 hk)]
    exact fields_congr fun k hk => (ite_eq_left hk).symm
  rw [fields_split, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (fields_lt fun k hk => big k (by omega)), Nat.zero_add, mask,
    fields_and (fun k hk => big (a + k) (by omega)) fun k _ => by split <;> norm_num,
    fields_extend r fun k hk _ => by rw [ite_eq_right (not_lt.2 hk), Nat.and_zero]]
  refine fields_congr fun k hk => ?_
  rw [ite_eq_left hk, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hf _ (by omega))]

/-- `x a + z b` with two table numbers that have the sum 1. -/
theorem mix_fields {n a b : ℕ} (hab : a + b = 2 ^ 26) {x z : ℕ → ℕ} (hx : ∀ k < n, x k ≤ 2 ^ 60)
    (hz : ∀ k < n, z k ≤ 2 ^ 60) :
    Table.mix (fields 128 (fun _ => 2 ^ 64 - 1) n) (fields 128 x n) a (fields 128 z n) b =
      fields 128 (fun k => (x k * a + z k * b) / 2 ^ 26) n := by
  change Table.roundDown _ 26 (fields 128 x n * a + fields 128 z n * b) = _
  rw [Nat.mul_comm _ a, Nat.mul_comm _ b, fields_mul, fields_mul, fields_add, round_fields (by norm_num)]
  · exact fields_congr fun k _ => by rw [Nat.mul_comm a, Nat.mul_comm b]
  · intro k hk
    have h1 := Nat.mul_le_mul_left a (hx k hk)
    have h2 := Nat.mul_le_mul_left b (hz k hk)
    have h3 : a * 2 ^ 60 + b * 2 ^ 60 = 2 ^ 86 := by rw [← Nat.add_mul, hab, ← pow_add]
    refine lt_of_le_of_lt (Nat.add_le_add h1 h2) ?_
    rw [h3]
    norm_num

/-! ## The guard digit -/

theorem and_guard {x : ℕ} (h : x < 2 ^ 101) : x &&& 2 ^ 100 = if 2 ^ 100 ≤ x then 2 ^ 100 else 0 := by
  rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  split
  · have e : x / 2 ^ 100 = 1 := by omega
    rw [e]
    rfl
  · have e : x / 2 ^ 100 = 0 := by omega
    rw [e]
    rfl

/-- `κ/2 + 2^20 + 1 - z` in every field, with the guard digit. No field borrows, because `z` is at most 1. -/
theorem lowered_fields {n κ : ℕ} {z : ℕ → ℕ} (hz : ∀ k < n, z k ≤ 2 ^ 60) :
    Table.lowered (fields 128 (fun _ => 1) n) κ (fields 128 z n) =
      fields 128 (fun k => 2 ^ 100 + (κ / 2 + 2 ^ 20 + 2 ^ 60 - z k)) n := by
  have value : κ >>> 1 + 1267650600229382323001311100928 = 2 ^ 100 + (κ / 2 + 2 ^ 20 + 2 ^ 60) := by
    rw [Nat.shiftRight_eq_div_pow, pow_one]
    omega
  change (κ >>> 1 + 1267650600229382323001311100928) * fields 128 (fun _ => 1) n - fields 128 z n = _
  have above : 2 ^ 60 ≤ (2 ^ 100 + (κ / 2 + 2 ^ 20 + 2 ^ 60)) * 1 := by omega
  rw [value, fields_mul, fields_sub (f := fun _ => (2 ^ 100 + (κ / 2 + 2 ^ 20 + 2 ^ 60)) * 1) (g := z)
    fun k hk => (hz k hk).trans above]
  refine fields_congr fun k hk => ?_
  have := hz k hk
  omega

/-- The larger one of two values. The first number has the guard digits, so no field borrows, and the digit is still
there if its value is not the smaller one. -/
theorem larger_fields {n : ℕ} {y a : ℕ → ℕ} (hy : ∀ k < n, y k < 2 ^ 100) (ha : ∀ k < n, a k < 2 ^ 100) :
    Table.larger (fields 128 (fun _ => 2 ^ 100) n) (fields 128 y n) (fields 128 (fun k => 2 ^ 100 + a k) n) =
      fields 128 (fun k => max (y k) (a k)) n := by
  have d : fields 128 (fun k => 2 ^ 100 + a k) n - fields 128 y n = fields 128 (fun k => 2 ^ 100 + a k - y k) n :=
    fields_sub fun k hk => by have := hy k hk; omega
  have small : ∀ k < n, 2 ^ 100 + a k - y k < 2 ^ 128 := fun k hk => by have := ha k hk; omega
  have e : fields 128 (fun k => 2 ^ 100 + a k - y k) n &&& fields 128 (fun _ => 2 ^ 100) n =
      fields 128 (fun k => 2 ^ 100 * if y k ≤ a k then 1 else 0) n := by
    rw [fields_and small fun _ _ => by norm_num]
    refine fields_congr fun k hk => ?_
    have h1 := hy k hk
    have h2 := ha k hk
    rw [and_guard (by omega)]
    by_cases h : y k ≤ a k
    · rw [ite_eq_left h, ite_eq_left (by omega), mul_one]
    · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]
  have copy : fields 128 (fun k => 2 ^ 100 * if y k ≤ a k then 1 else 0) n >>> 100 =
      fields 128 (fun k => if y k ≤ a k then 1 else 0) n := by
    rw [← fields_mul, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos 100)]
  have select : fields 128 (fun k => 2 ^ 100 * if y k ≤ a k then 1 else 0) n -
      fields 128 (fun k => if y k ≤ a k then 1 else 0) n =
      fields 128 (fun k => if y k ≤ a k then 2 ^ 100 - 1 else 0) n := by
    rw [fields_sub fun k _ => Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 100)]
    refine fields_congr fun k _ => ?_
    split <;> norm_num
  have rise : fields 128 (fun k => 2 ^ 100 + a k - y k) n &&&
      fields 128 (fun k => if y k ≤ a k then 2 ^ 100 - 1 else 0) n = fields 128 (fun k => a k - y k) n := by
    rw [fields_and small fun k _ => by split <;> norm_num]
    refine fields_congr fun k hk => ?_
    have h2 := ha k hk
    by_cases h : y k ≤ a k
    · rw [ite_eq_left h, Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 100 + a k - y k = 2 ^ 100 + (a k - y k) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right h, Nat.and_zero]
      omega
  change fields 128 y n + ((fields 128 (fun k => 2 ^ 100 + a k) n - fields 128 y n) &&&
    (((fields 128 (fun k => 2 ^ 100 + a k) n - fields 128 y n) &&& fields 128 (fun _ => 2 ^ 100) n) -
      ((fields 128 (fun k => 2 ^ 100 + a k) n - fields 128 y n) &&& fields 128 (fun _ => 2 ^ 100) n) >>> 100)) = _
  rw [d, e, copy, select, rise, fields_add]
  exact fields_congr fun k _ => by omega

/-! ## Descents of all fields at once -/

variable {N : Entries} {K : Columns}

theorem descend_fields (n : ℕ) (x : ℕ → Mask → ℕ) (i : Mask) :
    K.descend .nil (fun j => fields 128 (fun k => x k j) n) i = fields 128 (fun k => K.descend .nil (x k) i) n := by
  simp only [Columns.descend, nearNat]
  rw [← fields_add 128 n (fun k => ∑ g ∈ range 8, if fall g i = 0 then 0 else K.C g .nil i * x k (fall g i))
    fun k => K.c .nil i * x k 0, ← fields_mul, ← fields_sum]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  split
  · exact (fields_zero 128 n).symm
  · exact fields_mul 128 n _ _

theorem get_descend_round {rows : Table.Tree (List ℕ)} (h : RowsOf K rows)
    (row : ∀ i, Site i → K.descend .nil (fun _ => 1) i ≤ 2 ^ 60) {n : ℕ} {x : ℕ → Mask → ℕ}
    (hx : ∀ k < n, ∀ i, Site i → x k i ≤ 2 ^ 60) {v : Table.Tree ℕ} (hv : shallow 8 v)
    (values : ∀ m < 256, v.get m = fields 128 (fun k => x k (site m)) n) {m : ℕ} (hm : m < 256) :
    (Table.descend (Table.roundDown (fields 128 (fun _ => 2 ^ 64 - 1) n) 60) rows v).get m =
      fields 128 (fun k => K.descend .nil (x k) (site m) / 2 ^ 60) n := by
  rw [get_descend _ h hv (w := fun j => fields 128 (fun k => x k j) n) values hm, descend_fields,
    round_fields le_rfl fun k hk => ?_]
  refine lt_of_le_of_lt ((descend_mul_le .nil (hx k hk) (site m)).trans
    (Nat.mul_le_mul_left _ (row _ (site_site m)))) ?_
  norm_num

/-! ## The next function -/

/-- The maximum over the numbers of descents. -/
theorem maxima_spec {rows : Table.Tree (List ℕ)} (h : RowsOf K rows)
    (row : ∀ i, Site i → K.descend .nil (fun _ => 1) i ≤ 2 ^ 60) {n g : ℕ} {G : ℕ → Domino.Forest}
    (hY : ∀ k < n, ∀ i, Site i → K.Y g (G k) i ≤ 2 ^ 60) (l : List (Table.Tree ℕ)) : ∀ (j : ℕ)
    (v b : Table.Tree ℕ) (B : ℕ → Mask → ℕ), ChancesFrom K j l → j + l.length ≤ 9 → shallow 8 v →
    (∀ m < 256, v.get m = fields 128 (fun k => K.power g (G k) j (site m)) n) → b.complete 8 = true →
    (∀ m < 256, b.get m = fields 128 (fun k => B k (site m)) n) → (∀ k < n, ∀ i, Site i → B k i < 2 ^ 100) →
    (Table.maxima (fields 128 (fun _ => 2 ^ 64 - 1) n) (fields 128 (fun _ => 1) n) (fields 128 (fun _ => 2 ^ 100) n)
      rows l v b).complete 8 = true ∧ ∀ m < 256, (Table.maxima (fields 128 (fun _ => 2 ^ 64 - 1) n)
      (fields 128 (fun _ => 1) n) (fields 128 (fun _ => 2 ^ 100) n) rows l v b).get m =
      fields 128 (fun k => max (B k (site m)) ((Ico (j + 1) (j + 1 + l.length)).sup fun t =>
        K.chance t (site m) / 2 + 2 ^ 20 + 2 ^ 60 - K.power g (G k) t (site m))) n := by
  induction l with
  | nil =>
    intro j v b B _ _ _ _ hb values _
    refine ⟨hb, fun m hm => ?_⟩
    change b.get m = _
    rw [values m hm]
    exact fields_congr fun k _ => by simp
  | cons t r ih =>
    intro j v b B chances hj hv powers hb values small
    obtain ⟨ht, chance, later⟩ := chances
    rw [List.length_cons] at hj
    let M := fields 128 (fun _ => 2 ^ 64 - 1) n
    let v' := Table.descend (Table.roundDown M 60) rows v
    have hP : ∀ j, ∀ k < n, ∀ i, Site i → K.power g (G k) j i ≤ 2 ^ 60 := fun j k hk => power_le row (hY k hk) j
    have hv' : v'.complete 8 = true := complete_sumRows _ h.complete _ _
    have powers' : ∀ m < 256, v'.get m = fields 128 (fun k => K.power g (G k) (j + 1) (site m)) n :=
      fun m hm => get_descend_round h row (hP j) hv powers hm
    let a : ℕ → Mask → ℕ := fun k i => K.chance (j + 1) i / 2 + 2 ^ 20 + 2 ^ 60 - K.power g (G k) (j + 1) i
    have ha : ∀ k i, Site i → a k i < 2 ^ 100 := by
      intro k i hi
      have := chance_le row (j + 1) i hi
      simp only [a]
      omega
    let b' := Table.Tree.zip (Table.larger (fields 128 (fun _ => 2 ^ 100) n)) b
      (Table.Tree.zip (Table.lowered (fields 128 (fun _ => 1) n)) t v')
    have hb' : b'.complete 8 = true := complete_zip _ hb _
    have values' : ∀ m < 256, b'.get m = fields 128 (fun k => max (B k (site m)) (a k (site m))) n := by
      intro m hm
      rw [get_zip _ hb (shallow_of_complete (complete_zip _ ht _)), get_zip _ ht (shallow_of_complete hv'),
        values m hm, chance m hm, powers' m hm, lowered_fields fun k hk => hP (j + 1) k hk _ (site_site m),
        larger_fields (fun k hk => small k hk _ (site_site m)) fun k _ => ha k _ (site_site m)]
    obtain ⟨c, e⟩ := ih (j + 1) v' b' (fun k i => max (B k i) (a k i)) later (by omega) (shallow_of_complete hv')
      powers' hb' values' fun k hk i hi => max_lt (small k hk i hi) (ha k i hi)
    refine ⟨c, fun m hm => (e m hm).trans (fields_congr fun k _ => ?_)⟩
    have index : Ico (j + 1) (j + 1 + (t :: r).length) = insert (j + 1) (Ico (j + 1 + 1) (j + 1 + 1 + r.length)) := by
      ext x
      simp only [List.length_cons, mem_Ico, mem_insert]
      omega
    rw [index, sup_insert, max_assoc]

theorem max_sup (S : Finset ℕ) (c : ℕ) (a b : ℕ → ℕ) :
    max c (S.sup fun j => a j + c - b j) = c + S.sup fun j => a j - b j := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S _ ih =>
    rw [sup_insert, sup_insert]
    omega

/-- The next function plus `1/2`, forest by forest. -/
theorem next_spec {rows : Table.Tree (List ℕ)} (h : RowsOf K rows)
    (row : ∀ i, Site i → K.descend .nil (fun _ => 1) i ≤ 2 ^ 60) {n g : ℕ} {G : ℕ → Domino.Forest}
    (hY : ∀ k < n, ∀ i, Site i → K.Y g (G k) i ≤ 2 ^ 60) {l : List (Table.Tree ℕ)} (chances : ChancesFrom K 0 l)
    (nine : l.length = 9) {Y : Table.Tree ℕ} (complete : Y.complete 8 = true)
    (values : ∀ m < 256, Y.get m = fields 128 (fun k => K.Y g (G k) (site m)) n) {m : ℕ} (hm : m < 256) :
    (Table.nextFunction (fields 128 (fun _ => 2 ^ 64 - 1) n) (fields 128 (fun _ => 1) n)
      (fields 128 (fun _ => 2 ^ 100) n) rows l Y).get m = fields 128 (fun k => K.next g (G k) (site m)) n := by
  have start : ∀ m < 256, (Y.map fun _ => Nat.mul Table.one60 (fields 128 (fun _ => 1) n)).get m =
      fields 128 (fun _ => 2 ^ 60) n := by
    intro m _
    rw [get_map]
    exact fields_mul 128 n _ _
  obtain ⟨c, e⟩ := maxima_spec h row hY l 0 Y (Y.map fun _ => Nat.mul Table.one60 (fields 128 (fun _ => 1) n))
    (fun _ _ => 2 ^ 60) chances (by omega) (shallow_of_complete complete) values (complete_map _ complete) start
    fun _ _ _ _ => by norm_num
  have index : Ico (0 + 1) (0 + 1 + l.length) = Icc 1 9 := by
    ext x
    simp only [nine, mem_Ico, mem_Icc]
    omega
  rw [Table.nextFunction, get_zip _ complete (shallow_of_complete c), e m hm, values m hm, index]
  simp only [max_sup]
  change fields 128 _ n + fields 128 _ n - 1152921504590069760 * fields 128 (fun _ => 1) n = _
  rw [fields_add, fields_mul, fields_sub fun k _ => by omega]
  refine fields_congr fun k _ => ?_
  rw [Columns.next]
  omega

theorem complete_next {M ones E : ℕ} {rows : Table.Tree (List ℕ)} {l : List (Table.Tree ℕ)} {Y : Table.Tree ℕ}
    (h : Y.complete 8 = true) : (Table.nextFunction M ones E rows l Y).complete 8 = true := complete_zip _ h _

/-! ## Tokens -/

/-- The token values are at most 1. -/
theorem token_le {g : ℕ} {F : Domino.Forest} (hY : ∀ i, Site i → K.Y g F i ≤ 2 ^ 60) (m : ℕ) :
    ∀ i, K.token N g F m i ≤ 2 ^ 60 := by
  induction m with
  | zero => exact fun _ => hY 510 rfl
  | succ m ih =>
    intro i
    have total : N.q i + (2 ^ 26 - N.q i) = 2 ^ 26 := Nat.add_sub_cancel' (by have := N.q_le i; omega)
    refine Nat.div_le_of_le_mul ?_
    have h1 := Nat.mul_le_mul_right (N.q i) (ih (up i))
    have h2 := Nat.mul_le_mul_right (2 ^ 26 - N.q i) (hY _ (site_down i))
    refine (Nat.add_le_add h1 h2).trans ?_
    rw [← Nat.mul_add, total, Nat.mul_comm]

/-- If `m` openings lead to the state 511, more openings do not change the token. -/
theorem token_stable (g : ℕ) (F : Domino.Forest) (m : ℕ) : ∀ i, up^[m] i = 511 →
    K.token N g F m i = K.token N g F (m + 1) i := by
  induction m with
  | zero =>
    intro i hi
    have hi : i = 511 := hi
    subst hi
    have total : N.q 511 + (2 ^ 26 - N.q 511) = 2 ^ 26 := Nat.add_sub_cancel' (by have := N.q_le 511; omega)
    change K.Y g F 510 = (K.Y g F 510 * N.q 511 + K.Y g F (down 511) * (2 ^ 26 - N.q 511)) / 2 ^ 26
    rw [show down 511 = 510 from rfl, ← Nat.mul_add, total, Nat.mul_div_cancel _ (by norm_num)]
  | succ m ih =>
    intro i hi
    have e := ih (up i) (by rwa [Function.iterate_succ_apply] at hi)
    change (K.token N g F m (up i) * N.q i + _) / _ = (K.token N g F (m + 1) (up i) * N.q i + _) / _
    rw [e]

theorem token_nine (g : ℕ) (F : Domino.Forest) (i : Mask) : K.token N g F 9 i =
    (K.token N g F 9 (up i) * N.q i + K.Y g F (down i) * (2 ^ 26 - N.q i)) / 2 ^ 26 := by
  have h : up^[8] (up i) = 511 := by
    rw [← Function.iterate_succ_apply]
    exact up_nine i
  rw [← token_stable g F 8 (up i) h]
  rfl

theorem token_last (g : ℕ) (F : Domino.Forest) : K.token N g F 9 511 = K.Y g F 510 := by
  have h : ∀ m, K.token N g F m 511 = K.Y g F 510 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [← token_stable g F m 511 (Function.iterate_fixed rfl m), ih]
  exact h 9

section tokens
variable {n g : ℕ} {G : ℕ → Domino.Forest} {q : ℕ → ℕ} {s α : ℕ} {Y f : Table.Tree ℕ}

/-- The token after one more opening, for all fields. -/
theorem token_fields (hq : ∀ i : Mask, q i = N.q i) (hY : ∀ k < n, ∀ i, Site i → K.Y g (G k) i ≤ 2 ^ 60)
    (values : ∀ m < 256, Y.get m = fields 128 (fun k => K.Y g (G k) (site m)) n) (i : Mask) :
    Table.mix (fields 128 (fun _ => 2 ^ 64 - 1) n) (fields 128 (fun k => K.token N g (G k) 9 (up i)) n) (q i)
      (Y.get (Table.closed i / 2)) (Nat.sub Table.unit26 (q i)) =
      fields 128 (fun k => K.token N g (G k) 9 i) n := by
  have small := (down i).isLt
  have e : site (Table.closed i / 2) = down i := site_half (site_down i)
  have low : Table.closed i / 2 < 256 := by
    change (down i).val / 2 < 256
    omega
  have total : N.q i + (2 ^ 26 - N.q i) = 2 ^ 26 := Nat.add_sub_cancel' (by have := N.q_le i; omega)
  rw [values _ low, e, hq]
  refine (mix_fields total (fun k hk => token_le (hY k hk) 9 _) fun k hk => hY k hk _ (site_down i)).trans ?_
  exact fields_congr fun k _ => (token_nine g (G k) i).symm

/-- The walk visits every site below the state `k` that is at most `d` openings away. -/
theorem visits (hq : ∀ i : Mask, q i = N.q i) (hY : ∀ k < n, ∀ i, Site i → K.Y g (G k) i ≤ 2 ^ 60)
    (values : ∀ m < 256, Y.get m = fields 128 (fun k => K.Y g (G k) (site m)) n) (d : ℕ) : ∀ k : Mask,
    Table.tokensOK (fields 128 (fun _ => 2 ^ 64 - 1) n) s α q Y f d k
      (fields 128 (fun j => K.token N g (G j) 9 k) n) = true → ∀ i, Site i → ∀ m < d, up^[m + 1] i = k →
    Table.gapOK (fields 128 (fun _ => 2 ^ 64 - 1) n) s α (Y.get (i / 2)) (f.get (i / 2))
      (fields 128 (fun j => K.token N g (G j) 9 i) n) = true := by
  induction d with
  | zero => intro _ _ _ _ m hm; exact absurd hm (Nat.not_lt_zero m)
  | succ d ih =>
    intro k ok i hi m hm e
    let M := fields 128 (fun _ => 2 ^ 64 - 1) n
    let visit : ℕ → Bool := fun i =>
      let ti := Table.mix M (fields 128 (fun j => K.token N g (G j) 9 k) n) (q i) (Y.get (Table.closed i / 2))
        (Nat.sub Table.unit26 (q i))
      cond (Nat.beq (i % 2) 0) (Table.gapOK M s α (Y.get (i / 2)) (f.get (i / 2)) ti)
        (Table.tokensOK M s α q Y f d i ti)
    have ok : and (visit (k / 2)) (visit (k / 2 + 256)) = true := ok
    have step : ∀ j : Mask, up j = k → cond (Nat.beq (j % 2) 0)
        (Table.gapOK M s α (Y.get (j / 2)) (f.get (j / 2)) (fields 128 (fun h => K.token N g (G h) 9 j) n))
        (Table.tokensOK M s α q Y f d j (fields 128 (fun h => K.token N g (G h) 9 j) n)) = true := by
      intro j hj
      have both := Bool.and_eq_true_iff.1 ok
      have here : visit j = true := by
        have val : (2 * j.val + 1) % 512 = k.val := congrArg Fin.val hj
        have := j.isLt
        obtain h | h : j.val = k.val / 2 ∨ j.val = k.val / 2 + 256 := by omega
        · rw [h]; exact both.1
        · rw [h]; exact both.2
      simp only [visit] at here
      rwa [← hj, token_fields hq hY values j] at here
    cases m with
    | zero =>
      have here := step i e
      have even : i.val % 2 = 0 := hi
      rw [even] at here
      exact here
    | succ m =>
      rw [Function.iterate_succ_apply'] at e
      have here := step (up^[m + 1] i) e
      have odd : (up^[m + 1] i).val % 2 = 1 := by
        rw [Function.iterate_succ_apply']
        have := not_site_up (up^[m] i)
        simp only [Site] at this
        omega
      rw [odd] at here
      exact ih _ here i hi m (by omega) rfl

/-- Every site is at most eight openings away from the state 255. -/
theorem reach (i : Mask) : i.val % 2 = 0 → ∃ m < 8, up^[m + 1] i = 255 := by
  revert i
  decide +kernel

/-- The test of the tokens is the equation of the gap at every site and for every forest. -/
theorem tokens_spec (hq : ∀ i : Mask, q i = N.q i) (hs : s = N.s) (hα : α = N.α)
    (hY : ∀ k < n, ∀ i, Site i → K.Y g (G k) i ≤ 2 ^ 60)
    (values : ∀ m < 256, Y.get m = fields 128 (fun k => K.Y g (G k) (site m)) n) {x : ℕ → Mask → ℕ}
    (hx : ∀ k < n, ∀ i, Site i → x k i ≤ 2 ^ 60) (args : ∀ m < 256, f.get m = fields 128 (fun k => x k (site m)) n)
    (ok : Table.allTokensOK (fields 128 (fun _ => 2 ^ 64 - 1) n) s α q Y f = true) :
    ∀ k < n, ∀ i, Site i → K.Y g (G k) i = K.gapOf N g (G k) (x k i) i := by
  intro k hk i hi
  have ok : Table.tokensOK (fields 128 (fun _ => 2 ^ 64 - 1) n) s α q Y f 8 (255 : Mask)
      (Table.mix (fields 128 (fun _ => 2 ^ 64 - 1) n) (Y.get 255) (q (255 : Mask))
        (Y.get (Table.closed (255 : Mask) / 2)) (Nat.sub Table.unit26 (q (255 : Mask)))) = true := ok
  have top : Y.get 255 = fields 128 (fun k => K.token N g (G k) 9 (up 255)) n := by
    rw [values 255 (by norm_num)]
    exact fields_congr fun k _ => (token_last g (G k)).symm
  rw [top, token_fields hq hY values 255] at ok
  obtain ⟨m, hm, e⟩ := reach i hi
  have here := visits hq hY values 8 255 ok i hi m hm e
  have low : i.val / 2 < 256 := by have := i.isLt; omega
  have here : Table.mix (fields 128 (fun _ => 2 ^ 64 - 1) n) (f.get (i / 2)) α
      (fields 128 (fun j => K.token N g (G j) 9 i) n) s = Y.get (i / 2) := Nat.eq_of_beq_eq_true here
  have total : α + s = 2 ^ 26 := by rw [hα, hs, Nat.add_comm]; exact N.split
  have ht : ∀ k < n, K.token N g (G k) 9 i ≤ 2 ^ 60 := fun k hk => token_le (hY k hk) 9 i
  rw [values _ low, args _ low, site_half hi, mix_fields total (fun k hk => hx k hk i hi) ht] at here
  have same := fields_inj (fun k hk => ?_) (fun k hk => (hY k hk i hi).trans_lt (by norm_num)) here k hk
  · rw [← same, Columns.gapOf, hα, hs]
  · have h1 := Nat.mul_le_mul_right α (hx k hk i hi)
    have h2 := Nat.mul_le_mul_right s (ht k hk)
    refine lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (Nat.add_le_add h1 h2) ?_)
    rw [← Nat.mul_add, total]
    norm_num

end tokens

end Growth1324.Upper.Gaps
