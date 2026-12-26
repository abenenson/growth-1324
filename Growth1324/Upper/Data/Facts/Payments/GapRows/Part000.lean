import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 0 to 1023. -/

namespace GapColumns

theorem rows0 : real 0 64 = true := by decide +kernel
theorem rows1 : real 1 64 = true := by decide +kernel
theorem rows2 : real 2 64 = true := by decide +kernel
theorem rows3 : real 3 64 = true := by decide +kernel
theorem rows4 : real 4 64 = true := by decide +kernel
theorem rows5 : real 5 64 = true := by decide +kernel
theorem rows6 : real 6 64 = true := by decide +kernel
theorem rows7 : real 7 64 = true := by decide +kernel
theorem rows8 : real 8 64 = true := by decide +kernel
theorem rows9 : real 9 64 = true := by decide +kernel
theorem rows10 : real 10 64 = true := by decide +kernel
theorem rows11 : real 11 64 = true := by decide +kernel
theorem rows12 : real 12 64 = true := by decide +kernel
theorem rows13 : real 13 64 = true := by decide +kernel
theorem rows14 : real 14 64 = true := by decide +kernel
theorem rows15 : real 15 64 = true := by decide +kernel

theorem part0 : Real 0 1024 :=
  (good_of_block rows0 (by decide) (a := 0) (b := 64) rfl rfl).append <|
  (good_of_block rows1 (by decide) (a := 64) (b := 128) rfl rfl).append <|
  (good_of_block rows2 (by decide) (a := 128) (b := 192) rfl rfl).append <|
  (good_of_block rows3 (by decide) (a := 192) (b := 256) rfl rfl).append <|
  (good_of_block rows4 (by decide) (a := 256) (b := 320) rfl rfl).append <|
  (good_of_block rows5 (by decide) (a := 320) (b := 384) rfl rfl).append <|
  (good_of_block rows6 (by decide) (a := 384) (b := 448) rfl rfl).append <|
  (good_of_block rows7 (by decide) (a := 448) (b := 512) rfl rfl).append <|
  (good_of_block rows8 (by decide) (a := 512) (b := 576) rfl rfl).append <|
  (good_of_block rows9 (by decide) (a := 576) (b := 640) rfl rfl).append <|
  (good_of_block rows10 (by decide) (a := 640) (b := 704) rfl rfl).append <|
  (good_of_block rows11 (by decide) (a := 704) (b := 768) rfl rfl).append <|
  (good_of_block rows12 (by decide) (a := 768) (b := 832) rfl rfl).append <|
  (good_of_block rows13 (by decide) (a := 832) (b := 896) rfl rfl).append <|
  (good_of_block rows14 (by decide) (a := 896) (b := 960) rfl rfl).append <|
  (good_of_block rows15 (by decide) (a := 960) (b := 1024) rfl rfl)

end GapColumns
