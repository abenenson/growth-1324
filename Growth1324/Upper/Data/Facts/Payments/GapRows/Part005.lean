import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 5120 to 6143. -/

namespace GapColumns

theorem rows80 : real 80 64 = true := by decide +kernel
theorem rows81 : real 81 64 = true := by decide +kernel
theorem rows82 : real 82 64 = true := by decide +kernel
theorem rows83 : real 83 64 = true := by decide +kernel
theorem rows84 : real 84 64 = true := by decide +kernel
theorem rows85 : real 85 64 = true := by decide +kernel
theorem rows86 : real 86 64 = true := by decide +kernel
theorem rows87 : real 87 64 = true := by decide +kernel
theorem rows88 : real 88 64 = true := by decide +kernel
theorem rows89 : real 89 64 = true := by decide +kernel
theorem rows90 : real 90 64 = true := by decide +kernel
theorem rows91 : real 91 64 = true := by decide +kernel
theorem rows92 : real 92 64 = true := by decide +kernel
theorem rows93 : real 93 64 = true := by decide +kernel
theorem rows94 : real 94 64 = true := by decide +kernel
theorem rows95 : real 95 64 = true := by decide +kernel

theorem part5 : Real 5120 6144 :=
  (good_of_block rows80 (by decide) (a := 5120) (b := 5184) rfl rfl).append <|
  (good_of_block rows81 (by decide) (a := 5184) (b := 5248) rfl rfl).append <|
  (good_of_block rows82 (by decide) (a := 5248) (b := 5312) rfl rfl).append <|
  (good_of_block rows83 (by decide) (a := 5312) (b := 5376) rfl rfl).append <|
  (good_of_block rows84 (by decide) (a := 5376) (b := 5440) rfl rfl).append <|
  (good_of_block rows85 (by decide) (a := 5440) (b := 5504) rfl rfl).append <|
  (good_of_block rows86 (by decide) (a := 5504) (b := 5568) rfl rfl).append <|
  (good_of_block rows87 (by decide) (a := 5568) (b := 5632) rfl rfl).append <|
  (good_of_block rows88 (by decide) (a := 5632) (b := 5696) rfl rfl).append <|
  (good_of_block rows89 (by decide) (a := 5696) (b := 5760) rfl rfl).append <|
  (good_of_block rows90 (by decide) (a := 5760) (b := 5824) rfl rfl).append <|
  (good_of_block rows91 (by decide) (a := 5824) (b := 5888) rfl rfl).append <|
  (good_of_block rows92 (by decide) (a := 5888) (b := 5952) rfl rfl).append <|
  (good_of_block rows93 (by decide) (a := 5952) (b := 6016) rfl rfl).append <|
  (good_of_block rows94 (by decide) (a := 6016) (b := 6080) rfl rfl).append <|
  (good_of_block rows95 (by decide) (a := 6080) (b := 6144) rfl rfl)

end GapColumns
