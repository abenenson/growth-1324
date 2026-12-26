import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 3072 to 4095. -/

namespace GapColumns

theorem rows48 : real 48 64 = true := by decide +kernel
theorem rows49 : real 49 64 = true := by decide +kernel
theorem rows50 : real 50 64 = true := by decide +kernel
theorem rows51 : real 51 64 = true := by decide +kernel
theorem rows52 : real 52 64 = true := by decide +kernel
theorem rows53 : real 53 64 = true := by decide +kernel
theorem rows54 : real 54 64 = true := by decide +kernel
theorem rows55 : real 55 64 = true := by decide +kernel
theorem rows56 : real 56 64 = true := by decide +kernel
theorem rows57 : real 57 64 = true := by decide +kernel
theorem rows58 : real 58 64 = true := by decide +kernel
theorem rows59 : real 59 64 = true := by decide +kernel
theorem rows60 : real 60 64 = true := by decide +kernel
theorem rows61 : real 61 64 = true := by decide +kernel
theorem rows62 : real 62 64 = true := by decide +kernel
theorem rows63 : real 63 64 = true := by decide +kernel

theorem part3 : Real 3072 4096 :=
  (good_of_block rows48 (by decide) (a := 3072) (b := 3136) rfl rfl).append <|
  (good_of_block rows49 (by decide) (a := 3136) (b := 3200) rfl rfl).append <|
  (good_of_block rows50 (by decide) (a := 3200) (b := 3264) rfl rfl).append <|
  (good_of_block rows51 (by decide) (a := 3264) (b := 3328) rfl rfl).append <|
  (good_of_block rows52 (by decide) (a := 3328) (b := 3392) rfl rfl).append <|
  (good_of_block rows53 (by decide) (a := 3392) (b := 3456) rfl rfl).append <|
  (good_of_block rows54 (by decide) (a := 3456) (b := 3520) rfl rfl).append <|
  (good_of_block rows55 (by decide) (a := 3520) (b := 3584) rfl rfl).append <|
  (good_of_block rows56 (by decide) (a := 3584) (b := 3648) rfl rfl).append <|
  (good_of_block rows57 (by decide) (a := 3648) (b := 3712) rfl rfl).append <|
  (good_of_block rows58 (by decide) (a := 3712) (b := 3776) rfl rfl).append <|
  (good_of_block rows59 (by decide) (a := 3776) (b := 3840) rfl rfl).append <|
  (good_of_block rows60 (by decide) (a := 3840) (b := 3904) rfl rfl).append <|
  (good_of_block rows61 (by decide) (a := 3904) (b := 3968) rfl rfl).append <|
  (good_of_block rows62 (by decide) (a := 3968) (b := 4032) rfl rfl).append <|
  (good_of_block rows63 (by decide) (a := 4032) (b := 4096) rfl rfl)

end GapColumns
