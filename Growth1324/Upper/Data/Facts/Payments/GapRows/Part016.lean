import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 16384 to 16795. -/

namespace GapColumns

theorem rows256 : real 256 64 = true := by decide +kernel
theorem rows257 : real 257 64 = true := by decide +kernel
theorem rows258 : real 258 64 = true := by decide +kernel
theorem rows259 : real 259 64 = true := by decide +kernel
theorem rows260 : real 260 64 = true := by decide +kernel
theorem rows261 : real 261 64 = true := by decide +kernel
theorem rows262 : real 262 28 = true := by decide +kernel

theorem part16 : Real 16384 16796 :=
  (good_of_block rows256 (by decide) (a := 16384) (b := 16448) rfl rfl).append <|
  (good_of_block rows257 (by decide) (a := 16448) (b := 16512) rfl rfl).append <|
  (good_of_block rows258 (by decide) (a := 16512) (b := 16576) rfl rfl).append <|
  (good_of_block rows259 (by decide) (a := 16576) (b := 16640) rfl rfl).append <|
  (good_of_block rows260 (by decide) (a := 16640) (b := 16704) rfl rfl).append <|
  (good_of_block rows261 (by decide) (a := 16704) (b := 16768) rfl rfl).append <|
  (good_of_block rows262 (by decide) (a := 16768) (b := 16796) rfl rfl)

end GapColumns
