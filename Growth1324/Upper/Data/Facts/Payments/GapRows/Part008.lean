import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 8192 to 9215. -/

namespace GapColumns

theorem rows128 : real 128 64 = true := by decide +kernel
theorem rows129 : real 129 64 = true := by decide +kernel
theorem rows130 : real 130 64 = true := by decide +kernel
theorem rows131 : real 131 64 = true := by decide +kernel
theorem rows132 : real 132 64 = true := by decide +kernel
theorem rows133 : real 133 64 = true := by decide +kernel
theorem rows134 : real 134 64 = true := by decide +kernel
theorem rows135 : real 135 64 = true := by decide +kernel
theorem rows136 : real 136 64 = true := by decide +kernel
theorem rows137 : real 137 64 = true := by decide +kernel
theorem rows138 : real 138 64 = true := by decide +kernel
theorem rows139 : real 139 64 = true := by decide +kernel
theorem rows140 : real 140 64 = true := by decide +kernel
theorem rows141 : real 141 64 = true := by decide +kernel
theorem rows142 : real 142 64 = true := by decide +kernel
theorem rows143 : real 143 64 = true := by decide +kernel

theorem part8 : Real 8192 9216 :=
  (good_of_block rows128 (by decide) (a := 8192) (b := 8256) rfl rfl).append <|
  (good_of_block rows129 (by decide) (a := 8256) (b := 8320) rfl rfl).append <|
  (good_of_block rows130 (by decide) (a := 8320) (b := 8384) rfl rfl).append <|
  (good_of_block rows131 (by decide) (a := 8384) (b := 8448) rfl rfl).append <|
  (good_of_block rows132 (by decide) (a := 8448) (b := 8512) rfl rfl).append <|
  (good_of_block rows133 (by decide) (a := 8512) (b := 8576) rfl rfl).append <|
  (good_of_block rows134 (by decide) (a := 8576) (b := 8640) rfl rfl).append <|
  (good_of_block rows135 (by decide) (a := 8640) (b := 8704) rfl rfl).append <|
  (good_of_block rows136 (by decide) (a := 8704) (b := 8768) rfl rfl).append <|
  (good_of_block rows137 (by decide) (a := 8768) (b := 8832) rfl rfl).append <|
  (good_of_block rows138 (by decide) (a := 8832) (b := 8896) rfl rfl).append <|
  (good_of_block rows139 (by decide) (a := 8896) (b := 8960) rfl rfl).append <|
  (good_of_block rows140 (by decide) (a := 8960) (b := 9024) rfl rfl).append <|
  (good_of_block rows141 (by decide) (a := 9024) (b := 9088) rfl rfl).append <|
  (good_of_block rows142 (by decide) (a := 9088) (b := 9152) rfl rfl).append <|
  (good_of_block rows143 (by decide) (a := 9152) (b := 9216) rfl rfl)

end GapColumns
