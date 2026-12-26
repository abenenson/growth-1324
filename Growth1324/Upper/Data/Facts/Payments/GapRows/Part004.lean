import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 4096 to 5119. -/

namespace GapColumns

theorem rows64 : real 64 64 = true := by decide +kernel
theorem rows65 : real 65 64 = true := by decide +kernel
theorem rows66 : real 66 64 = true := by decide +kernel
theorem rows67 : real 67 64 = true := by decide +kernel
theorem rows68 : real 68 64 = true := by decide +kernel
theorem rows69 : real 69 64 = true := by decide +kernel
theorem rows70 : real 70 64 = true := by decide +kernel
theorem rows71 : real 71 64 = true := by decide +kernel
theorem rows72 : real 72 64 = true := by decide +kernel
theorem rows73 : real 73 64 = true := by decide +kernel
theorem rows74 : real 74 64 = true := by decide +kernel
theorem rows75 : real 75 64 = true := by decide +kernel
theorem rows76 : real 76 64 = true := by decide +kernel
theorem rows77 : real 77 64 = true := by decide +kernel
theorem rows78 : real 78 64 = true := by decide +kernel
theorem rows79 : real 79 64 = true := by decide +kernel

theorem part4 : Real 4096 5120 :=
  (good_of_block rows64 (by decide) (a := 4096) (b := 4160) rfl rfl).append <|
  (good_of_block rows65 (by decide) (a := 4160) (b := 4224) rfl rfl).append <|
  (good_of_block rows66 (by decide) (a := 4224) (b := 4288) rfl rfl).append <|
  (good_of_block rows67 (by decide) (a := 4288) (b := 4352) rfl rfl).append <|
  (good_of_block rows68 (by decide) (a := 4352) (b := 4416) rfl rfl).append <|
  (good_of_block rows69 (by decide) (a := 4416) (b := 4480) rfl rfl).append <|
  (good_of_block rows70 (by decide) (a := 4480) (b := 4544) rfl rfl).append <|
  (good_of_block rows71 (by decide) (a := 4544) (b := 4608) rfl rfl).append <|
  (good_of_block rows72 (by decide) (a := 4608) (b := 4672) rfl rfl).append <|
  (good_of_block rows73 (by decide) (a := 4672) (b := 4736) rfl rfl).append <|
  (good_of_block rows74 (by decide) (a := 4736) (b := 4800) rfl rfl).append <|
  (good_of_block rows75 (by decide) (a := 4800) (b := 4864) rfl rfl).append <|
  (good_of_block rows76 (by decide) (a := 4864) (b := 4928) rfl rfl).append <|
  (good_of_block rows77 (by decide) (a := 4928) (b := 4992) rfl rfl).append <|
  (good_of_block rows78 (by decide) (a := 4992) (b := 5056) rfl rfl).append <|
  (good_of_block rows79 (by decide) (a := 5056) (b := 5120) rfl rfl)

end GapColumns
