module

public import Growth1324.Upper.Equations.Gaps.Programs

@[expose] public section

/-! # The equations of the seven gaps

`gap_equations`: the tests of the module `Table.Gaps` say that the stored numbers satisfy `GapEquations`. The kernel
has tested six parts of 1153 fields, and together they cover the 6918 forests with at most nine vertices.

**The function after the last gap.** The kernel has tested only that it is at most 0, and only for nonempty forests.
`last_part` says exactly this. There is no test for the empty forest and none from below, and no statement here needs
one. That the fields of this function are not too large for the test follows from the bounds of the stored values. -/

open Finset

namespace Growth1324.Upper.Gaps

/-! ## The masks of one part -/

/-- All fields but the first one, and the first field. -/
theorem fields_first (n M : ℕ) (h : 0 < n) :
    fields 128 (fun k => if k = 0 then 0 else M) n + M = fields 128 (fun _ => M) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [Nat.succ_eq_add_one, fields_cons, fields_cons, ite_eq_left rfl, Nat.zero_add, Nat.add_comm]
  rfl

theorem mul_ones (n a : ℕ) : Nat.mul a (fields 128 (fun _ => 1) n) = fields 128 (fun _ => a) n :=
  (fields_mul 128 n a _).trans (fields_congr fun _ _ => Nat.mul_one a)

theorem part_masks : Table.partMask = fields 128 (fun _ => 2 ^ 64 - 1) 1153 ∧
    Table.partOnes = fields 128 (fun _ => 1) 1153 ∧ Table.partGuard = fields 128 (fun _ => 2 ^ 100) 1153 ∧
    Table.partNonempty = fields 128 (fun k => if k = 0 then 0 else 2 ^ 64 - 1) 1153 := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 Table.part_masks_ok
  obtain ⟨mask, ones⟩ := Bool.and_eq_true_iff.1 a
  obtain ⟨guard, rest⟩ := Bool.and_eq_true_iff.1 b
  have mask : Table.partMask = fields 128 (fun _ => 2 ^ 64 - 1) 1153 :=
    (Nat.eq_of_beq_eq_true mask).trans (repeated_eq 1153 _)
  have rest : Table.partNonempty + (2 ^ 64 - 1) = Table.partMask := Nat.eq_of_beq_eq_true rest
  refine ⟨mask, (Nat.eq_of_beq_eq_true ones).trans (repeated_eq 1153 _),
    (Nat.eq_of_beq_eq_true guard).trans (repeated_eq 1153 _), ?_⟩
  rw [mask, ← fields_first 1153 (2 ^ 64 - 1) (by norm_num)] at rest
  exact Nat.add_right_cancel rest

/-! ## The rows for the empty forest -/

theorem sameList_eq : ∀ {l l' : List ℕ}, Table.sameList l l' = true → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    rw [Nat.eq_of_beq_eq_true a, sameList_eq b]

/-- The first field, read with 64 bits, is the value of the empty forest. -/
theorem head_eq {x : ℕ} (h : value x .nil ≤ 2 ^ 59) : Table.head x = value x .nil := by
  change x &&& (2 ^ 64 - 1) = _
  rw [value, place_nil, Nat.mul_zero, pow_zero, Nat.div_one] at h ⊢
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem rows_of : RowsOf columns Table.rows where
  complete := (Bool.and_eq_true_iff.1 Table.shapes_ok).1
  row := ⟨Table.endColumn, Table.zeroColumn,
    fun n hn => (sameList_eq (allBelow_iff.1 Table.rows_ok n hn)).symm,
    fun i => head_eq (c_le (F := .nil) (Nat.zero_le _) i),
    fun i _ hg => head_eq (C_le (F := .nil) hg (Nat.zero_le _) i)⟩

theorem rowSum_le (ts : List (Table.Tree ℕ)) (ws : List ℕ) (x : ℕ) (h : ∀ t ∈ ts, t.value ≤ 1) :
    Table.rowSum ts ws x ≤ x + Table.rowTotal ws := by
  induction ts generalizing ws x with
  | nil => exact Nat.le_add_right _ _
  | cons t ts ih => cases ws with
    | nil => exact Nat.le_add_right _ _
    | cons w ws =>
      have one := Nat.mul_le_mul_right w (h t List.mem_cons_self)
      have rest := ih ws (x + t.value * w) fun t ht => h t (List.mem_cons_of_mem _ ht)
      change Table.rowSum ts ws (x + t.value * w) ≤ x + (w + Table.rowTotal ws)
      omega

/-- One descent over the empty forest has probability at most 1. -/
theorem row_le (i : Mask) (hi : Site i) : columns.descend .nil (fun _ => 1) i ≤ 2 ^ 60 := by
  have low : i.val / 2 < 256 := by have := i.isLt; omega
  have ones : ∀ t ∈ (Table.Tree.leaf 1 :: Table.shifts 8 (Table.Tree.leaf 1)), t = Table.Tree.leaf 1 := by
    simp [Table.shifts, Table.Tree.left]
  have e := get_descend id rows_of (shallow_leaf 8 1) (w := fun _ => 1) (fun _ _ => rfl) low
  rw [site_half hi] at e
  have walk := get_sumRows id (rows := Table.rows) (d := 8) false
    (ts := Table.Tree.leaf 1 :: Table.shifts 8 (Table.Tree.leaf 1)) rows_of.complete
    (fun t ht => by rw [ones t ht]; exact shallow_leaf 8 1) low
  have total : Table.rowTotal (Table.rows.get (i / 2)) ≤ 2 ^ 60 :=
    Nat.le_of_ble_eq_true (get_of_all Table.rows_bounded _)
  refine (e.symm.trans walk).le.trans ((rowSum_le _ _ 0 fun t ht => ?_).trans ((Nat.zero_add _).le.trans total))
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
  rw [ones t' ht']
  exact le_rfl

/-- The nine trees of upper values. -/
theorem nine_bounds : ChancesFrom columns 0 Table.descentBounds :=
  bounds_spec rows_of 0 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 Table.shapes_ok).2).2
    (complete_map _ rows_of.complete) (fun _ _ => get_map _ _ _) Table.descent_bounds

theorem nine_length : Table.descentBounds.length = 9 :=
  Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 Table.shapes_ok).2).1

/-! ## One part of the forests -/

/-- The forest in the field `k` of the part `p`. -/
noncomputable def partForest (p k : ℕ) : Domino.Forest := forestAt (1153 * p + k)

theorem size_partForest {p k : ℕ} (hp : p < 6) (hk : k < 1153) : size (partForest p k) ≤ 9 := by
  rw [← place_lt_nine, partForest, place_forestAt]
  omega

/-- The six parts cover all forests with at most nine vertices. -/
theorem exists_part {F : Domino.Forest} (hF : size F ≤ 9) :
    ∃ p < 6, ∃ k < 1153, partForest p k = F ∧ (F ≠ .nil → ¬(p = 0 ∧ k = 0)) := by
  have h := place_lt_nine.2 hF
  refine ⟨place F / 1153, by omega, place F % 1153, by omega, ?_, fun hF h => hF ?_⟩
  · rw [partForest, Nat.div_add_mod, forestAt_place]
  · have e : place F = 0 := by omega
    rw [← forestAt_place F, e, forestAt_zero]

theorem part_Y_le {g p : ℕ} (hg : g ≤ 7) (hp : p < 6) :
    ∀ k < 1153, ∀ i, Site i → columns.Y g (partForest p k) i ≤ 2 ^ 60 :=
  fun _ hk _ hi => Y_le hg (size_partForest hp hk) hi

/-- The numbers that a batch reads are the values of the gap for the forests of its part. -/
theorem part_values {g p : ℕ} (h1 : 1 ≤ g) (h7 : g ≤ 7) (hp : p < 6) : ∀ m < 256,
    ((Table.part p).of (Table.gapValue g)).get m =
      fields 128 (fun k => columns.Y g (partForest p k) (site m)) 1153 := by
  intro m hm
  have small : ∀ k < 1153 * p + (1153 + (5765 - 1153 * p)), columns.Y g (forestAt k) (site m) < 2 ^ 64 := by
    intro k hk
    have size : size (forestAt k) ≤ 9 := by
      rw [← place_lt_nine, place_forestAt]
      omega
    exact (Y_le h7 size (site_site m)).trans_lt (by norm_num)
  have cut := part_fields small
  have all := fields_Y h1 h7 (site_site m)
  rw [show 1153 * p + (1153 + (5765 - 1153 * p)) = 6918 by omega, all, ← part_masks.1, site_val hm] at cut
  rw [Table.Range.of, get_build 8 _ hm]
  have shift : (Table.part p).shift = 128 * (1153 * p) := by
    change 147584 * p = _
    omega
  rw [shift]
  exact cut

/-- The next function is far below the guard digit. -/
theorem next_lt {g p k : ℕ} (hg : g ≤ 7) (hp : p < 6) (hk : k < 1153) {i : Mask} (hi : Site i) :
    columns.next g (partForest p k) i < 2 ^ 62 := by
  have y := part_Y_le hg hp k hk i hi
  have most : ((Icc 1 9).sup fun j => columns.chance j i / 2 + 2 ^ 20 - columns.power g (partForest p k) j i) ≤
      2 ^ 60 := by
    refine Finset.sup_le fun j hj => ?_
    have c := chance_le row_le j i hi
    have h := (mem_Icc.1 hj).2
    omega
  rw [Columns.next]
  omega

/-- The function that a batch computes from the values of the gap. -/
noncomputable def partNext (p g : ℕ) : Table.Tree ℕ :=
  Table.nextFunction (Table.part p).mask (Table.part p).ones (Table.part p).guard Table.rows Table.descentBounds
    ((Table.part p).of (Table.gapValue g))

theorem partNext_values {g p : ℕ} (h1 : 1 ≤ g) (h7 : g ≤ 7) (hp : p < 6) : ∀ m < 256,
    (partNext p g).get m = fields 128 (fun k => columns.next g (partForest p k) (site m)) 1153 := by
  intro m hm
  have e := next_spec rows_of row_le (part_Y_le h7 hp) nine_bounds nine_length
    (Y := (Table.part p).of (Table.gapValue g)) (complete_build 8 _) (part_values h1 h7 hp) hm
  rw [← part_masks.1, ← part_masks.2.1, ← part_masks.2.2.1] at e
  exact e

/-! ## The tests of the kernel -/

theorem gap_tests {n p : ℕ} (h1 : 1 ≤ n) (h6 : n ≤ 6) (hp : p < 6) : Table.gapBatch n p = true := by
  interval_cases n <;> interval_cases p
  exacts [Table.gap_1_0, Table.gap_1_1, Table.gap_1_2, Table.gap_1_3, Table.gap_1_4, Table.gap_1_5,
    Table.gap_2_0, Table.gap_2_1, Table.gap_2_2, Table.gap_2_3, Table.gap_2_4, Table.gap_2_5,
    Table.gap_3_0, Table.gap_3_1, Table.gap_3_2, Table.gap_3_3, Table.gap_3_4, Table.gap_3_5,
    Table.gap_4_0, Table.gap_4_1, Table.gap_4_2, Table.gap_4_3, Table.gap_4_4, Table.gap_4_5,
    Table.gap_5_0, Table.gap_5_1, Table.gap_5_2, Table.gap_5_3, Table.gap_5_4, Table.gap_5_5,
    Table.gap_6_0, Table.gap_6_1, Table.gap_6_2, Table.gap_6_3, Table.gap_6_4, Table.gap_6_5]

theorem last_tests {p : ℕ} (hp : p < 6) : Table.lastBatch p = true := by
  interval_cases p
  exacts [Table.last_0, Table.last_1, Table.last_2, Table.last_3, Table.last_4, Table.last_5]

/-- One gap for one part: the next function plus `1/2` is at most 1, and the next values satisfy their equation. -/
theorem gap_part {n p : ℕ} (h1 : 1 ≤ n) (h6 : n ≤ 6) (hp : p < 6) : ∀ k < 1153, ∀ i, Site i →
    columns.next n (partForest p k) i ≤ 2 ^ 60 ∧
      columns.Y (n + 1) (partForest p k) i =
        columns.gapOf entries (n + 1) (partForest p k) (columns.next n (partForest p k) i) i := by
  have ok := gap_tests h1 h6 hp
  rw [Table.gapBatch, Table.stepOK] at ok
  obtain ⟨most, tokens⟩ := Bool.and_eq_true_iff.1 ok
  have most : ((partNext p n).all fun x => Table.fieldsLe Table.partGuard x
    (Nat.mul Table.one60 Table.partOnes)) = true := most
  have tokens : Table.allTokensOK Table.partMask Table.givenS Table.givenAlpha Table.givenQ.get
    ((Table.part p).of (Table.gapValue (n + 1))) (partNext p n) = true := tokens
  have values := partNext_values h1 (by omega) hp
  have le : ∀ k < 1153, ∀ i, Site i → columns.next n (partForest p k) i ≤ 2 ^ 60 := by
    intro k hk i hi
    have low : i.val / 2 < 256 := by have := i.isLt; omega
    have test := get_of_all most (i / 2)
    have unit : Nat.mul Table.one60 Table.partOnes = fields 128 (fun _ => 2 ^ 60) 1153 := by
      rw [part_masks.2.1]
      exact mul_ones 1153 Table.one60
    rw [values _ low, site_half hi, part_masks.2.2.1, unit] at test
    exact (fieldsLe_iff (fun k hk => (next_lt (by omega) hp hk hi).trans (by norm_num)) fun _ _ => by norm_num).1
      test k hk
  rw [part_masks.1] at tokens
  have equation := tokens_spec (N := entries) (K := columns) (g := n + 1) (G := partForest p) (fun _ => rfl) rfl rfl
    (part_Y_le (by omega) hp) (part_values (by omega) (by omega) hp) (x := fun k => columns.next n (partForest p k))
    le values tokens
  exact fun k hk i hi => ⟨le k hk i hi, equation k hk i hi⟩

/-- The choice between two masks. The lemmas are about arbitrary numbers, so that no step compares the long numbers
themselves. -/
theorem cond_zero (a b : ℕ) : cond (Nat.beq 0 0) a b = a := rfl

theorem cond_succ (p a b : ℕ) : cond (Nat.beq (p + 1) 0) a b = b := rfl

/-- The function after the last gap for one part, for nonempty forests. -/
theorem last_part {p : ℕ} (hp : p < 6) : ∀ k < 1153, ¬(p = 0 ∧ k = 0) → ∀ i, Site i →
    columns.next 7 (partForest p k) i ≤ 2 ^ 59 := by
  intro k hk nonempty i hi
  have ok := last_tests hp
  rw [Table.lastBatch, Table.lastOK] at ok
  have low : i.val / 2 < 256 := by have := i.isLt; omega
  have test : Table.fieldsLe Table.partGuard
      (Nat.land ((partNext p 7).get (i / 2)) (cond (Nat.beq p 0) Table.partNonempty Table.partMask))
      (Nat.mul 576460752303423488 Table.partOnes) = true := get_of_all ok (i / 2)
  have half : Nat.mul 576460752303423488 Table.partOnes = fields 128 (fun _ => 2 ^ 59) 1153 := by
    rw [part_masks.2.1]
    exact (mul_ones _ _).trans (fields_congr fun _ _ => by norm_num)
  have mask : cond (Nat.beq p 0) Table.partNonempty Table.partMask =
      fields 128 (fun k => if p = 0 ∧ k = 0 then 0 else 2 ^ 64 - 1) 1153 := by
    cases p with
    | zero =>
      refine (cond_zero Table.partNonempty Table.partMask).trans ?_
      rw [part_masks.2.2.2]
      exact fields_congr fun k _ => by simp only [true_and]
    | succ p =>
      refine (cond_succ p Table.partNonempty Table.partMask).trans ?_
      rw [part_masks.1]
      exact fields_congr fun k _ => (ite_eq_right fun h => Nat.succ_ne_zero p h.1).symm
  have small : ∀ k < 1153, columns.next 7 (partForest p k) i < 2 ^ 62 := fun k hk => next_lt le_rfl hp hk hi
  have select : Nat.land (fields 128 (fun k => columns.next 7 (partForest p k) i) 1153)
      (fields 128 (fun k => if p = 0 ∧ k = 0 then 0 else 2 ^ 64 - 1) 1153) =
      fields 128 (fun k => if p = 0 ∧ k = 0 then 0 else columns.next 7 (partForest p k) i) 1153 := by
    refine (fields_and (fun k hk => (small k hk).trans (by norm_num)) fun k _ => by split <;> norm_num).trans ?_
    refine fields_congr fun k hk => ?_
    split
    · exact Nat.and_zero _
    · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ((small k hk).trans (by norm_num))]
  rw [partNext_values (by norm_num) le_rfl hp _ low, site_half hi, mask, select, part_masks.2.2.1, half] at test
  have le := (fieldsLe_iff (fun k hk => ?_) fun _ _ => by norm_num).1 test k hk
  · rwa [ite_eq_right nonempty] at le
  · split
    · norm_num
    · exact (small k hk).trans (by norm_num)

/-! ## All forests -/

end Growth1324.Upper.Gaps

namespace Growth1324.Upper
open Gaps

/-- What the tests of the seven gaps say. -/
theorem gap_equations : GapEquations entries columns where
  row_le := row_le
  next_le n F i h1 h6 _ hF hi := by
    obtain ⟨p, hp, k, hk, rfl, _⟩ := exists_part hF
    exact (gap_part h1 h6 hp k hk i hi).1
  Y_next n F i h1 h6 _ hF hi := by
    obtain ⟨p, hp, k, hk, rfl, _⟩ := exists_part hF
    exact (gap_part h1 h6 hp k hk i hi).2
  last F i h hF hi := by
    obtain ⟨p, hp, k, hk, rfl, nonempty⟩ := exists_part hF
    exact last_part hp k hk (nonempty h) i hi

end Growth1324.Upper
