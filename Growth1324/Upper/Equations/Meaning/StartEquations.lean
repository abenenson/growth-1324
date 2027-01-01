module

public import Growth1324.Upper.Equations.Meaning.Masks.Eight
public import Growth1324.Upper.Equations.Meaning.Masks.Nine
public import Growth1324.Upper.Equations.Meaning.Masks.Sizes
public import Growth1324.Upper.Equations.Meaning.Masks.Survival
public import Growth1324.Upper.Equations.Meaning.Survival

@[expose] public section

/-! # The equations of first descents and survival

The kernel has tested the stored numbers site by site. The modules before this one say what such a test means for each
forest. Here the stored numbers are put in, and `start_equations` collects the result: the values of first descents, of
survival and of the first gap satisfy their equations exactly, with every rounding. -/

namespace Growth1324.Upper

/-! ## The stored data -/

theorem stored_masks :
    Table.fields8 = Table.repeated 2056 (2 ^ 64 - 1) ∧ Table.fields9 = Table.repeated 6918 (2 ^ 64 - 1) ∧
      Table.guard8 = Table.repeated 2056 (2 ^ 100) ∧ Table.guard9 = Table.repeated 6918 (2 ^ 100) ∧
        Table.ones9 = Table.repeated 6918 1 ∧ Table.wide14 = Table.repeated (2 ^ 14) (2 ^ 64 - 1) := by
  have h := Table.masks_ok
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨f8, f9⟩, g8, g9⟩, o9, w14⟩ := h
  rw [show 2 ^ 64 - 1 = 18446744073709551615 by norm_num, show 2 ^ 100 = 1267650600228229401496703205376 by norm_num,
    show 2 ^ 14 = 16384 by norm_num]
  exact ⟨Nat.eq_of_beq_eq_true f8, Nat.eq_of_beq_eq_true f9, Nat.eq_of_beq_eq_true g8, Nat.eq_of_beq_eq_true g9,
    Nat.eq_of_beq_eq_true o9, Nat.eq_of_beq_eq_true w14⟩

theorem stored_C (i : Mask) {g : ℕ} (hg : g < 8) : Table.endColumn i.val g = long 9 fun F => columns.C g F i := by
  rw [long, first_nine]
  exact (fields_C hg i).symm

theorem stored_c (i : Mask) : Table.zeroColumn i.val = long 9 fun F => columns.c F i := by
  rw [long, first_nine]
  exact (fields_c i).symm

theorem stored_Z {i : Mask} (h : Site i) : Table.survivalValue i.val = long 10 fun F => columns.Y 0 F i := by
  rw [long, first_ten]
  exact (fields_Y_zero h).symm

theorem stored_Y {i : Mask} (h : Site i) : Table.gapValue 1 i.val = long 10 fun F => columns.Y 1 F i := by
  rw [long, first_ten]
  exact (fields_Y (le_refl 1) (by norm_num) h).symm

/-- At a site the value for the end state 0 is at most `1/2 · (2/3)^|F|`. -/
theorem stored_site {F : Domino.Forest} (hF : size F < 9) {i : Mask} (h : Site i) :
    columns.c F i * 3 ^ size F ≤ 2 ^ 59 * 2 ^ size F := by
  have hi : i.val % 2 = 0 := h
  have lt := i.isLt
  have test := allBelow_iff.1 Table.zero_bounds (i.val / 2) (by omega)
  obtain ⟨eq, small⟩ := tableIs_spec (a := 9) (by norm_num) half_ok
  rw [show 2 * (i.val / 2) = i.val by omega, eq, stored_c, stored_masks.2.2.1, ← first_nine, repeated_eq] at test
  have le := (fieldsLe_iff (fun k hk => (c_le (Nat.lt_succ_iff.1 (size_forestAt.2 hk)) i).trans_lt (by norm_num))
    fun k hk => (small _ (size_forestAt.2 hk)).trans_lt (by norm_num)).1 test (place F) (place_lt.2 hF)
  rw [forestAt_place] at le
  exact (Nat.mul_le_mul_right _ le).trans (Nat.div_mul_le_self _ _)

theorem layout8_levels : ∀ t < 8, levelOK Table.layout8 12 9 t = true := by
  intro t ht
  interval_cases t
  exacts [layout8_0, layout8_1, layout8_2, layout8_3, layout8_4, layout8_5, layout8_6, layout8_7]

theorem layout9_levels : ∀ t < 9, levelOK Table.layout9 14 10 t = true := by
  intro t ht
  interval_cases t
  exacts [layout9_0, layout9_1, layout9_2, layout9_3, layout9_4, layout9_5, layout9_6, layout9_7, layout9_8]

theorem layout9_marks : ∀ t < 9, marksOK Table.layout9 13 10 t = true := by
  intro t ht
  interval_cases t
  exacts [marks_0, marks_1, marks_2, marks_3, marks_4, marks_5, marks_6, marks_7, marks_8]

theorem descent_setting :
    DescentSetting Table.descentData Table.endColumn Table.zeroColumn entries columns where
  mask := by rw [first_nine]; exact stored_masks.1
  layout := layout_spec (by norm_num) (by norm_num) layout8_ok
  levels := layout8_levels
  ups := (Bool.and_eq_true_iff.1 ups_ok).1
  ups_length := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.1 ups_ok).2
  s := rfl
  α := rfl
  q _ := rfl
  C i _ hg := stored_C i hg
  c := stored_c
  C_le _ hg _ i hF := C_le hg (Nat.lt_succ_iff.1 hF) i
  c_le _ i hF := c_le (Nat.lt_succ_iff.1 hF) i
  c_site _ _ hF h := stored_site hF h

theorem survival_setting :
    SurvivalSetting Table.survivalData Table.endColumn Table.zeroColumn Table.survivalValue (Table.gapValue 1)
      entries columns where
  mask := by rw [first_ten]; exact stored_masks.2.1
  guard := by rw [first_ten]; exact stored_masks.2.2.2.1
  ones := by rw [first_ten]; exact stored_masks.2.2.2.2.1
  wide := stored_masks.2.2.2.2.2
  layout := layout_spec (by norm_num) (by norm_num) layout9_ok
  levels := layout9_levels
  marks := layout9_marks
  prices := ⟨Table.givenR.get, prices_ok, fun _ => rfl⟩
  places := by rw [first_ten]; norm_num
  s := rfl
  α := rfl
  q _ := rfl
  C i _ hg := stored_C i hg
  c := stored_c
  Z _ h := stored_Z h
  Y _ h := stored_Y h
  C_le _ hg _ i hF := C_le hg (Nat.lt_succ_iff.1 hF) i
  c_le _ i hF := c_le (Nat.lt_succ_iff.1 hF) i
  Z_le _ _ hF h := Y_le (by norm_num) (Nat.lt_succ_iff.1 hF) h
  Y_le _ _ hF h := Y_le (by norm_num) (Nat.lt_succ_iff.1 hF) h

/-! ## The tests of all states -/

theorem descents_all (i : Mask) :
    Table.descentOK Table.descentData Table.endColumn Table.zeroColumn (up i).val = true := by
  have odd : ∀ i : Mask, (up i).val % 2 = 1 := by decide +kernel
  have odd := odd i
  have lt := (up i).isLt
  have all : ∀ n < 16, Table.descentBatch n = true := by
    intro n hn
    interval_cases n
    exacts [Table.descents_0, Table.descents_1, Table.descents_2, Table.descents_3, Table.descents_4,
      Table.descents_5, Table.descents_6, Table.descents_7, Table.descents_8, Table.descents_9, Table.descents_10,
      Table.descents_11, Table.descents_12, Table.descents_13, Table.descents_14, Table.descents_15]
  have test := allBelow_iff.1 (all ((up i).val / 32) (by omega)) ((up i).val % 32 / 2) (by omega)
  rwa [show 32 * ((up i).val / 32) + 2 * ((up i).val % 32 / 2) + 1 = (up i).val by omega] at test

theorem survival_all {i : Mask} (h : Site i) :
    Table.survivalOK Table.survivalData Table.endColumn Table.zeroColumn Table.survivalValue (Table.gapValue 1)
      i.val = true := by
  have even : i.val % 2 = 0 := h
  have lt := i.isLt
  have all : ∀ n < 32, Table.survivalBatch n = true := by
    intro n hn
    interval_cases n
    exacts [Table.survival_0, Table.survival_1, Table.survival_2, Table.survival_3, Table.survival_4,
      Table.survival_5, Table.survival_6, Table.survival_7, Table.survival_8, Table.survival_9, Table.survival_10,
      Table.survival_11, Table.survival_12, Table.survival_13, Table.survival_14, Table.survival_15,
      Table.survival_16, Table.survival_17, Table.survival_18, Table.survival_19, Table.survival_20,
      Table.survival_21, Table.survival_22, Table.survival_23, Table.survival_24, Table.survival_25,
      Table.survival_26, Table.survival_27, Table.survival_28, Table.survival_29, Table.survival_30,
      Table.survival_31]
  have test := allBelow_iff.1 (all (i.val / 16) (by omega)) (i.val % 16 / 2) (by omega)
  rwa [show 16 * (i.val / 16) + 2 * (i.val % 16 / 2) = i.val by omega] at test

theorem site_equations {i : Mask} (h : Site i) : SiteEquations entries columns i :=
  survival_equations survival_setting h (survival_all h)

/-- **The stored numbers satisfy the equations of first descents, of survival and of the first gap.** -/
theorem start_equations : StartEquations entries columns where
  C_le _ _ i hF away := C_le (lt_of_fall away) hF i
  c_le _ i hF := c_le hF i
  Y_le _ _ _ hn hF h := Y_le hn hF h
  c_site _ _ hF h := stored_site (Nat.lt_succ_of_le hF) h
  C_odd _ F i hF h away := (C_equations descent_setting (descents_all i) away).1 h F (Nat.lt_succ_of_le hF)
  C_nil _ i h away := ((C_equations descent_setting (descents_all i) away).2 h).1
  C_node _ A B i hF h away :=
    ((C_equations descent_setting (descents_all i) away).2 h).2 A B (Nat.lt_succ_of_le hF)
  c_odd F i hF h := (c_equations descent_setting (descents_all i)).1 h F (Nat.lt_succ_of_le hF)
  c_nil i h := ((c_equations descent_setting (descents_all i)).2 h).1
  c_node A B i hF h := ((c_equations descent_setting (descents_all i)).2 h).2 A B (Nat.lt_succ_of_le hF)
  taken_le t F _ hF h := (site_equations h).taken_le t F (Nat.lt_succ_of_le hF)
  Y_nil _ h := Y_nil h
  Y_root t F _ hF ht h := (site_equations h).Y_root t F (Nat.lt_succ_of_le hF) ht
  start_nonneg F _ ne hF h := (site_equations h).start_nonneg F ne (Nat.lt_succ_of_le hF)
  start_le F _ ne hF h := (site_equations h).start_le F ne (Nat.lt_succ_of_le hF)
  Y_one F _ ne hF h := (site_equations h).Y_one F ne (Nat.lt_succ_of_le hF)

end Growth1324.Upper
