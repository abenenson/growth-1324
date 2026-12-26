import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 12288 to 13311. -/

namespace GapColumns

theorem rows192 : real 192 64 = true := by decide +kernel
theorem rows193 : real 193 64 = true := by decide +kernel
theorem rows194 : real 194 64 = true := by decide +kernel
theorem rows195 : real 195 64 = true := by decide +kernel
theorem rows196 : real 196 64 = true := by decide +kernel
theorem rows197 : real 197 64 = true := by decide +kernel
theorem rows198 : real 198 64 = true := by decide +kernel
theorem rows199 : real 199 64 = true := by decide +kernel
theorem rows200 : real 200 64 = true := by decide +kernel
theorem rows201 : real 201 64 = true := by decide +kernel
theorem rows202 : real 202 64 = true := by decide +kernel
theorem rows203 : real 203 64 = true := by decide +kernel
theorem rows204 : real 204 64 = true := by decide +kernel
theorem rows205 : real 205 64 = true := by decide +kernel
theorem rows206 : real 206 64 = true := by decide +kernel
theorem rows207 : real 207 64 = true := by decide +kernel

theorem part12 : Real 12288 13312 :=
  (good_of_block rows192 (by decide) (a := 12288) (b := 12352) rfl rfl).append <|
  (good_of_block rows193 (by decide) (a := 12352) (b := 12416) rfl rfl).append <|
  (good_of_block rows194 (by decide) (a := 12416) (b := 12480) rfl rfl).append <|
  (good_of_block rows195 (by decide) (a := 12480) (b := 12544) rfl rfl).append <|
  (good_of_block rows196 (by decide) (a := 12544) (b := 12608) rfl rfl).append <|
  (good_of_block rows197 (by decide) (a := 12608) (b := 12672) rfl rfl).append <|
  (good_of_block rows198 (by decide) (a := 12672) (b := 12736) rfl rfl).append <|
  (good_of_block rows199 (by decide) (a := 12736) (b := 12800) rfl rfl).append <|
  (good_of_block rows200 (by decide) (a := 12800) (b := 12864) rfl rfl).append <|
  (good_of_block rows201 (by decide) (a := 12864) (b := 12928) rfl rfl).append <|
  (good_of_block rows202 (by decide) (a := 12928) (b := 12992) rfl rfl).append <|
  (good_of_block rows203 (by decide) (a := 12992) (b := 13056) rfl rfl).append <|
  (good_of_block rows204 (by decide) (a := 13056) (b := 13120) rfl rfl).append <|
  (good_of_block rows205 (by decide) (a := 13120) (b := 13184) rfl rfl).append <|
  (good_of_block rows206 (by decide) (a := 13184) (b := 13248) rfl rfl).append <|
  (good_of_block rows207 (by decide) (a := 13248) (b := 13312) rfl rfl)

end GapColumns
