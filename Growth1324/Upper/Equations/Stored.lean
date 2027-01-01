module

public import Growth1324.Upper.Table.Ranges
public import Growth1324.Upper.Equations.Rounded
public import Growth1324.Upper.LongNumbers.Operations
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # The stored numbers, forest by forest

`columns` reads the long numbers of the packed check as one value for each forest, state and column, and `entries` are
the numbers of the table. A long number is `fields 128 f n`, where the field `k` belongs to the forest `forestAt k`.
`fields_value` and `value_fields` change between this form and `value`. The tests of the ranges say that a stored
number has this form and how large its values are. -/

open Finset

namespace Growth1324.Upper

/-- The stored numbers, forest by forest. -/
noncomputable def columns : Columns where
  C g F i := value (Table.endColumn i g) F
  c F i := value (Table.zeroColumn i) F
  Y n F i := if n = 0 then value (Table.survivalValue i) F else value (Table.gapValue n i) F

/-! ## Long numbers and values -/

theorem value_forestAt (x k : ℕ) : value x (forestAt k) = x / 2 ^ (128 * k) % 2 ^ 128 := by
  rw [value, place_forestAt]

theorem value_lt (x : ℕ) (F : Domino.Forest) : value x F < 2 ^ 128 := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- A number with at most `n` fields has the values of the forests `forestAt 0, …, forestAt (n - 1)` as its fields. -/
theorem fields_value {n x : ℕ} (h : x < 2 ^ (128 * n)) : fields 128 (fun k => value x (forestAt k)) n = x := by
  simp only [value_forestAt]
  induction n generalizing x with
  | zero =>
    rw [Nat.mul_zero, pow_zero, Nat.lt_one_iff] at h
    simp [fields, h]
  | succ n ih =>
    have tail : x / 2 ^ 128 < 2 ^ (128 * n) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      exact h
    have e := ih tail
    rw [fields_cons, fields_congr (g := fun k => x / 2 ^ 128 / 2 ^ (128 * k) % 2 ^ 128) fun k _ => by
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ, Nat.add_comm 128], e, Nat.mul_zero, pow_zero, Nat.div_one]
    exact Nat.mod_add_div _ _

/-- The value of a forest is the content of its field. -/
theorem value_fields {n : ℕ} {f : ℕ → ℕ} (h : ∀ k < n, f k < 2 ^ 128) {F : Domino.Forest} (hF : place F < n) :
    value (fields 128 f n) F = f (place F) := by
  have e := fields_value (fields_lt h)
  have := fields_inj (fun k _ => value_lt _ _) h e _ hF
  rwa [forestAt_place] at this

/-- Two long numbers with the same values are equal, field by field. -/
theorem value_of_eq {n x : ℕ} {f : ℕ → ℕ} (h : ∀ k < n, f k < 2 ^ 128) (e : fields 128 f n = x)
    {F : Domino.Forest} (hF : place F < n) : value x F = f (place F) := by rw [← e, value_fields h hF]

/-! ## How many fields there are -/

/-- There are 2056 forests with at most eight vertices. -/
theorem first_nine : first 9 0 = 2056 := by
  have h := congrArg (fun l => (l.getD 9 []).getD 0 0) first_values
  simpa [List.range, List.range.loop] using h

/-- There are 6918 forests with at most nine vertices. -/
theorem first_ten : first 10 0 = 6918 := by
  have h := congrArg (fun l => (l.getD 9 []).getD 10 0) first_values
  rw [first_succ_zero]
  simpa [List.range, List.range.loop] using h

theorem place_lt_eight {F : Domino.Forest} : place F < 2056 ↔ size F ≤ 8 := by
  rw [← first_nine, place_lt, Nat.lt_succ_iff]

theorem place_lt_nine {F : Domino.Forest} : place F < 6918 ↔ size F ≤ 9 := by
  rw [← first_ten, place_lt, Nat.lt_succ_iff]

/-! ## The tests of the ranges -/

theorem allBelow_iff {n : ℕ} {p : ℕ → Bool} : Table.allBelow n p = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [Table.allBelow]
  | succ n ih =>
    change (Table.allBelow n p && p n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    exact ⟨fun h k hk => (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (h.1 k) fun e => e ▸ h.2,
      fun h => ⟨fun k hk => h k (by omega), h n (by omega)⟩⟩

theorem repeated_eq (n v : ℕ) : Table.repeated n v = fields 128 (fun _ => v) n := by
  have ones : ∀ n, (2 ^ 128 - 1) * fields 128 (fun _ => 1) n + 1 = 2 ^ (128 * n) := by
    intro n
    induction n with
    | zero => simp [fields]
    | succ n ih =>
      rw [fields_cons, Nat.mul_succ, pow_add, ← ih]
      ring
  have e : 2 ^ (128 * n) - 1 = (2 ^ 128 - 1) * fields 128 (fun _ => 1) n := by rw [← ones n, Nat.add_sub_cancel]
  change (2 ^ (128 * n) - 1) / (2 ^ 128 - 1) * v = _
  rw [e, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_comm, fields_mul]
  simp

theorem and_full64 {n : ℕ} {f : ℕ → ℕ} (hf : ∀ k < n, f k < 2 ^ 128) :
    fields 128 f n &&& fields 128 (fun _ => 2 ^ 64 - 1) n = fields 128 (fun k => f k % 2 ^ 64) n := by
  rw [fields_and hf fun _ _ => by norm_num]
  exact fields_congr fun k _ => Nat.and_two_pow_sub_one_eq_mod _ _

/-- Values of at most 64 bits are compared by the guard digit `2^100`. -/
theorem fieldsLe_iff {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ k < n, f k < 2 ^ 100) (hg : ∀ k < n, g k < 2 ^ 100) :
    Table.fieldsLe (fields 128 (fun _ => 2 ^ 100) n) (fields 128 f n) (fields 128 g n) = true ↔
      ∀ k < n, f k ≤ g k := by
  rw [← compare_fields 128 n 100 f g (by norm_num) fun k hk => ⟨hf k hk, hg k hk⟩]
  exact iff_of_eq Nat.beq_eq

/-- What a test of the range says. -/
theorem bounded_spec {n b x : ℕ} (hb : b < 2 ^ 100) (h : Table.bounded n b x = true) :
    fields 128 (fun k => value x (forestAt k)) n = x ∧ ∀ F, place F < n → value x F ≤ b := by
  obtain ⟨land, le⟩ := Bool.and_eq_true_iff.1 h
  have land : x &&& Table.repeated n (2 ^ 64 - 1) = x := Nat.eq_of_beq_eq_true land
  rw [repeated_eq] at land
  have full : fields 128 (fun _ => 2 ^ 64 - 1) n < 2 ^ (128 * n) := fields_lt fun _ _ => by norm_num
  have e : fields 128 (fun k => value x (forestAt k)) n = x := by
    refine fields_value ?_
    rw [← land]
    exact Nat.and_lt_two_pow _ full
  have small : ∀ k < n, value x (forestAt k) < 2 ^ 64 := by
    have a := and_full64 (n := n) fun k _ => value_lt x (forestAt k)
    rw [e, land] at a
    intro k hk
    have := fields_inj (fun k _ => (Nat.mod_lt _ (Nat.two_pow_pos 64)).trans (by norm_num))
      (fun k _ => value_lt _ _) (a.symm.trans e.symm) k hk
    rw [← this]
    exact Nat.mod_lt _ (Nat.two_pow_pos 64)
  refine ⟨e, fun F hF => ?_⟩
  have le : Table.fieldsLe (Table.repeated n (2 ^ 100)) x (Table.repeated n b) = true := le
  rw [repeated_eq, repeated_eq, ← e] at le
  have := (fieldsLe_iff (fun k hk => (small k hk).trans (by norm_num)) fun _ _ => hb).1 le _ hF
  rwa [forestAt_place] at this

private theorem batch {k n m : ℕ} (hm : 0 < m) (h : k < m * n) : k / m < n ∧ k % m < m ∧ m * (k / m) + k % m = k :=
  ⟨Nat.div_lt_of_lt_mul h, Nat.mod_lt _ hm, Nat.div_add_mod _ _⟩

theorem ends_bounded {i g : ℕ} (hi : i < 512) (hg : g < 8) :
    Table.bounded 2056 (2 ^ 59) (Table.endColumn i g) = true := by
  have all : ∀ n < 8, Table.endsBatch n = true := by
    intro n hn
    interval_cases n
    exacts [Table.ends_0, Table.ends_1, Table.ends_2, Table.ends_3, Table.ends_4, Table.ends_5, Table.ends_6,
      Table.ends_7]
  obtain ⟨a, b, e⟩ := batch (m := 64) (n := 8) (by norm_num) hi
  have := allBelow_iff.1 (allBelow_iff.1 (all _ a) _ b) g hg
  rwa [e] at this

theorem zero_bounded {i : ℕ} (hi : i < 512) : Table.bounded 2056 (2 ^ 59) (Table.zeroColumn i) = true :=
  allBelow_iff.1 Table.zeros_bounded i hi

theorem survival_range {i : ℕ} (hi : i < 512) (h : i % 2 = 0) :
    Table.bounded 6918 (2 ^ 60) (Table.survivalValue i) = true ∧ Table.head (Table.survivalValue i) = 2 ^ 60 := by
  have := allBelow_iff.1 Table.survival_bounded (i / 2) (by omega)
  rw [show 2 * (i / 2) = i by omega, Bool.and_eq_true] at this
  exact ⟨this.1, Nat.eq_of_beq_eq_true this.2⟩

theorem gap_range {n i : ℕ} (h1 : 1 ≤ n) (h7 : n ≤ 7) (hi : i < 512) (h : i % 2 = 0) :
    Table.bounded 6918 (2 ^ 60) (Table.gapValue n i) = true := by
  have all : Table.gapBounded n = true := by
    interval_cases n
    exacts [Table.gap_bounded_1, Table.gap_bounded_2, Table.gap_bounded_3, Table.gap_bounded_4,
      Table.gap_bounded_5, Table.gap_bounded_6, Table.gap_bounded_7]
  have := allBelow_iff.1 all (i / 2) (by omega)
  rwa [show 2 * (i / 2) = i by omega] at this

/-! ## The stored numbers as long numbers, and their bounds -/

theorem fall_of_le {g : ℕ} (hg : 8 ≤ g) (i : Mask) : fall g i = 0 := by
  have h : ∀ i : Mask, 2 ∣ (down i).val := by decide +kernel
  obtain ⟨k, hk⟩ := h i
  refine Fin.ext ?_
  change 2 ^ g * (down i).val % 512 = 0
  rw [hk, ← Nat.mul_assoc, ← pow_succ]
  exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega : 9 ≤ g + 1)) k)

theorem lt_of_fall {g : ℕ} {i : Mask} (h : fall g i ≠ 0) : g < 8 := by
  by_contra hg
  exact h (fall_of_le (not_lt.1 hg) i)

theorem fields_C {g : ℕ} (hg : g < 8) (i : Mask) :
    fields 128 (fun k => columns.C g (forestAt k) i) 2056 = Table.endColumn i g :=
  (bounded_spec (by norm_num) (ends_bounded i.isLt hg)).1

theorem fields_c (i : Mask) : fields 128 (fun k => columns.c (forestAt k) i) 2056 = Table.zeroColumn i :=
  (bounded_spec (by norm_num) (zero_bounded i.isLt)).1

theorem fields_Y_zero {i : Mask} (h : Site i) :
    fields 128 (fun k => columns.Y 0 (forestAt k) i) 6918 = Table.survivalValue i :=
  (bounded_spec (by norm_num) (survival_range i.isLt h).1).1

theorem fields_Y {n : ℕ} (h1 : 1 ≤ n) (h7 : n ≤ 7) {i : Mask} (h : Site i) :
    fields 128 (fun k => columns.Y n (forestAt k) i) 6918 = Table.gapValue n i := by
  simp only [columns, ite_eq_right (Nat.one_le_iff_ne_zero.1 h1)]
  exact (bounded_spec (by norm_num) (gap_range h1 h7 i.isLt h)).1

theorem C_le {g : ℕ} {F : Domino.Forest} (hg : g < 8) (hF : size F ≤ 8) (i : Mask) : columns.C g F i ≤ 2 ^ 59 :=
  (bounded_spec (by norm_num) (ends_bounded i.isLt hg)).2 F (place_lt_eight.2 hF)

theorem c_le {F : Domino.Forest} (hF : size F ≤ 8) (i : Mask) : columns.c F i ≤ 2 ^ 59 :=
  (bounded_spec (by norm_num) (zero_bounded i.isLt)).2 F (place_lt_eight.2 hF)

theorem Y_le {n : ℕ} {F : Domino.Forest} {i : Mask} (hn : n ≤ 7) (hF : size F ≤ 9) (h : Site i) :
    columns.Y n F i ≤ 2 ^ 60 := by
  obtain rfl | h1 := Nat.eq_zero_or_pos n
  · exact (bounded_spec (by norm_num) (survival_range i.isLt h).1).2 F (place_lt_nine.2 hF)
  · simp only [columns, ite_eq_right h1.ne']
    exact (bounded_spec (by norm_num) (gap_range h1 hn i.isLt h)).2 F (place_lt_nine.2 hF)

/-- The survival value of the empty forest is 1. -/
theorem Y_nil {i : Mask} (h : Site i) : columns.Y 0 .nil i = 2 ^ 60 := by
  obtain ⟨range, e⟩ := survival_range i.isLt h
  have small := (bounded_spec (by norm_num) range).2 .nil (by rw [place_nil]; norm_num)
  have e : Table.survivalValue i &&& (2 ^ 64 - 1) = 2 ^ 60 := e
  rw [Nat.and_two_pow_sub_one_eq_mod] at e
  change value (Table.survivalValue i) .nil = _
  change value (Table.survivalValue i) .nil ≤ _ at small
  rw [value, place_nil, Nat.mul_zero, pow_zero, Nat.div_one] at small ⊢
  omega

/-! ## The numbers of the table -/

theorem state_ok (i : Mask) : Table.stateOK Table.givenS Table.givenU Table.givenT Table.givenQ.get
    Table.givenH.get Table.givenR.get i = true :=
  allBelow_iff.1 (Bool.and_eq_true_iff.1 Table.states_ok).2 i i.isLt

theorem state_spec {s u t : ℕ} {q h r : ℕ → ℕ} {i : ℕ} (e : Table.stateOK s u t q h r i = true) :
    ((0 < q i ∧ 100 * q i ≤ 52 * 2 ^ 26) ∧ (0 < r i ∧ r i ≤ 2 ^ 26) ∧ 0 < h i) ∧
      u * r i * h (Table.opened i) ≤ 2 ^ 26 * q i * h i ∧ t * h (Table.closed i) ≤ (2 ^ 26 - q i) * h i := by
  simp only [Table.stateOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at e
  exact ⟨⟨e.1.1, e.1.2.1, e.1.2.2⟩, e.2.1⟩

private theorem numbers_spec {s α u t a b : ℕ} (hα : α = Nat.sub Table.unit26 s)
    (e : and (Nat.ble s Table.unit26) (and (and (Nat.ble (39 * Table.unit26) (100 * α))
      (Nat.ble (100 * α) (40 * Table.unit26))) (Nat.blt (b * Table.unit26 ^ 4) (a * α * s * u * t))) = true) :
    s + α = 2 ^ 26 ∧ (39 * 2 ^ 26 ≤ 100 * α ∧ 100 * α ≤ 40 * 2 ^ 26) ∧ b * (2 ^ 26) ^ 4 < a * α * s * u * t := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at e
  have hα : α = 2 ^ 26 - s := hα
  have le : s ≤ 2 ^ 26 := e.1
  exact ⟨by omega, e.2.1, e.2.2⟩

theorem numbers : Table.givenS + Table.givenAlpha = 2 ^ 26 ∧
    (39 * 2 ^ 26 ≤ 100 * Table.givenAlpha ∧ 100 * Table.givenAlpha ≤ 40 * 2 ^ 26) ∧ Table.givenBelow * (2 ^ 26) ^ 4 <
      Table.givenAbove * Table.givenAlpha * Table.givenS * Table.givenU * Table.givenT :=
  numbers_spec rfl Table.numbers_ok

/-- The numbers of the table. -/
noncomputable def entries : Entries where
  s := Table.givenS
  α := Table.givenAlpha
  u := Table.givenU
  t := Table.givenT
  q i := Table.givenQ.get i
  r i := Table.givenR.get i
  h i := Table.givenH.get i
  split := numbers.1
  α_low := numbers.2.1.1
  α_high := numbers.2.1.2
  q_pos i := (state_spec (state_ok i)).1.1.1
  q_le i := (state_spec (state_ok i)).1.1.2
  r_pos i := (state_spec (state_ok i)).1.2.1.1
  r_le i := (state_spec (state_ok i)).1.2.1.2
  r_zero := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 Table.states_ok).1
  h_pos i := (state_spec (state_ok i)).1.2.2
  opened i := (state_spec (state_ok i)).2.1
  closed i := (state_spec (state_ok i)).2.2
  bound := by
    have h := numbers.2.2
    rwa [Table.bound_is.1, Table.bound_is.2] at h

end Growth1324.Upper
