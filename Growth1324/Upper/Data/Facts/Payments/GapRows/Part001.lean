import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 1024 to 2047. -/

namespace GapColumns

theorem rows16 : real 16 64 = true := by decide +kernel
theorem rows17 : real 17 64 = true := by decide +kernel
theorem rows18 : real 18 64 = true := by decide +kernel
theorem rows19 : real 19 64 = true := by decide +kernel
theorem rows20 : real 20 64 = true := by decide +kernel
theorem rows21 : real 21 64 = true := by decide +kernel
theorem rows22 : real 22 64 = true := by decide +kernel
theorem rows23 : real 23 64 = true := by decide +kernel
theorem rows24 : real 24 64 = true := by decide +kernel
theorem rows25 : real 25 64 = true := by decide +kernel
theorem rows26 : real 26 64 = true := by decide +kernel
theorem rows27 : real 27 64 = true := by decide +kernel
theorem rows28 : real 28 64 = true := by decide +kernel
theorem rows29 : real 29 64 = true := by decide +kernel
theorem rows30 : real 30 64 = true := by decide +kernel
theorem rows31 : real 31 64 = true := by decide +kernel

theorem part1 : Real 1024 2048 :=
  (good_of_block rows16 (by decide) (a := 1024) (b := 1088) rfl rfl).append <|
  (good_of_block rows17 (by decide) (a := 1088) (b := 1152) rfl rfl).append <|
  (good_of_block rows18 (by decide) (a := 1152) (b := 1216) rfl rfl).append <|
  (good_of_block rows19 (by decide) (a := 1216) (b := 1280) rfl rfl).append <|
  (good_of_block rows20 (by decide) (a := 1280) (b := 1344) rfl rfl).append <|
  (good_of_block rows21 (by decide) (a := 1344) (b := 1408) rfl rfl).append <|
  (good_of_block rows22 (by decide) (a := 1408) (b := 1472) rfl rfl).append <|
  (good_of_block rows23 (by decide) (a := 1472) (b := 1536) rfl rfl).append <|
  (good_of_block rows24 (by decide) (a := 1536) (b := 1600) rfl rfl).append <|
  (good_of_block rows25 (by decide) (a := 1600) (b := 1664) rfl rfl).append <|
  (good_of_block rows26 (by decide) (a := 1664) (b := 1728) rfl rfl).append <|
  (good_of_block rows27 (by decide) (a := 1728) (b := 1792) rfl rfl).append <|
  (good_of_block rows28 (by decide) (a := 1792) (b := 1856) rfl rfl).append <|
  (good_of_block rows29 (by decide) (a := 1856) (b := 1920) rfl rfl).append <|
  (good_of_block rows30 (by decide) (a := 1920) (b := 1984) rfl rfl).append <|
  (good_of_block rows31 (by decide) (a := 1984) (b := 2048) rfl rfl)

end GapColumns
