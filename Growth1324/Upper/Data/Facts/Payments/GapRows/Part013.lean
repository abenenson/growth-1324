import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 13312 to 14335. -/

namespace GapColumns

theorem rows208 : real 208 64 = true := by decide +kernel
theorem rows209 : real 209 64 = true := by decide +kernel
theorem rows210 : real 210 64 = true := by decide +kernel
theorem rows211 : real 211 64 = true := by decide +kernel
theorem rows212 : real 212 64 = true := by decide +kernel
theorem rows213 : real 213 64 = true := by decide +kernel
theorem rows214 : real 214 64 = true := by decide +kernel
theorem rows215 : real 215 64 = true := by decide +kernel
theorem rows216 : real 216 64 = true := by decide +kernel
theorem rows217 : real 217 64 = true := by decide +kernel
theorem rows218 : real 218 64 = true := by decide +kernel
theorem rows219 : real 219 64 = true := by decide +kernel
theorem rows220 : real 220 64 = true := by decide +kernel
theorem rows221 : real 221 64 = true := by decide +kernel
theorem rows222 : real 222 64 = true := by decide +kernel
theorem rows223 : real 223 64 = true := by decide +kernel

theorem part13 : Real 13312 14336 :=
  (good_of_block rows208 (by decide) (a := 13312) (b := 13376) rfl rfl).append <|
  (good_of_block rows209 (by decide) (a := 13376) (b := 13440) rfl rfl).append <|
  (good_of_block rows210 (by decide) (a := 13440) (b := 13504) rfl rfl).append <|
  (good_of_block rows211 (by decide) (a := 13504) (b := 13568) rfl rfl).append <|
  (good_of_block rows212 (by decide) (a := 13568) (b := 13632) rfl rfl).append <|
  (good_of_block rows213 (by decide) (a := 13632) (b := 13696) rfl rfl).append <|
  (good_of_block rows214 (by decide) (a := 13696) (b := 13760) rfl rfl).append <|
  (good_of_block rows215 (by decide) (a := 13760) (b := 13824) rfl rfl).append <|
  (good_of_block rows216 (by decide) (a := 13824) (b := 13888) rfl rfl).append <|
  (good_of_block rows217 (by decide) (a := 13888) (b := 13952) rfl rfl).append <|
  (good_of_block rows218 (by decide) (a := 13952) (b := 14016) rfl rfl).append <|
  (good_of_block rows219 (by decide) (a := 14016) (b := 14080) rfl rfl).append <|
  (good_of_block rows220 (by decide) (a := 14080) (b := 14144) rfl rfl).append <|
  (good_of_block rows221 (by decide) (a := 14144) (b := 14208) rfl rfl).append <|
  (good_of_block rows222 (by decide) (a := 14208) (b := 14272) rfl rfl).append <|
  (good_of_block rows223 (by decide) (a := 14272) (b := 14336) rfl rfl)

end GapColumns
