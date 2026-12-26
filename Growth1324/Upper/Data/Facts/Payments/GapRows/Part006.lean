import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 6144 to 7167. -/

namespace GapColumns

theorem rows96 : real 96 64 = true := by decide +kernel
theorem rows97 : real 97 64 = true := by decide +kernel
theorem rows98 : real 98 64 = true := by decide +kernel
theorem rows99 : real 99 64 = true := by decide +kernel
theorem rows100 : real 100 64 = true := by decide +kernel
theorem rows101 : real 101 64 = true := by decide +kernel
theorem rows102 : real 102 64 = true := by decide +kernel
theorem rows103 : real 103 64 = true := by decide +kernel
theorem rows104 : real 104 64 = true := by decide +kernel
theorem rows105 : real 105 64 = true := by decide +kernel
theorem rows106 : real 106 64 = true := by decide +kernel
theorem rows107 : real 107 64 = true := by decide +kernel
theorem rows108 : real 108 64 = true := by decide +kernel
theorem rows109 : real 109 64 = true := by decide +kernel
theorem rows110 : real 110 64 = true := by decide +kernel
theorem rows111 : real 111 64 = true := by decide +kernel

theorem part6 : Real 6144 7168 :=
  (good_of_block rows96 (by decide) (a := 6144) (b := 6208) rfl rfl).append <|
  (good_of_block rows97 (by decide) (a := 6208) (b := 6272) rfl rfl).append <|
  (good_of_block rows98 (by decide) (a := 6272) (b := 6336) rfl rfl).append <|
  (good_of_block rows99 (by decide) (a := 6336) (b := 6400) rfl rfl).append <|
  (good_of_block rows100 (by decide) (a := 6400) (b := 6464) rfl rfl).append <|
  (good_of_block rows101 (by decide) (a := 6464) (b := 6528) rfl rfl).append <|
  (good_of_block rows102 (by decide) (a := 6528) (b := 6592) rfl rfl).append <|
  (good_of_block rows103 (by decide) (a := 6592) (b := 6656) rfl rfl).append <|
  (good_of_block rows104 (by decide) (a := 6656) (b := 6720) rfl rfl).append <|
  (good_of_block rows105 (by decide) (a := 6720) (b := 6784) rfl rfl).append <|
  (good_of_block rows106 (by decide) (a := 6784) (b := 6848) rfl rfl).append <|
  (good_of_block rows107 (by decide) (a := 6848) (b := 6912) rfl rfl).append <|
  (good_of_block rows108 (by decide) (a := 6912) (b := 6976) rfl rfl).append <|
  (good_of_block rows109 (by decide) (a := 6976) (b := 7040) rfl rfl).append <|
  (good_of_block rows110 (by decide) (a := 7040) (b := 7104) rfl rfl).append <|
  (good_of_block rows111 (by decide) (a := 7104) (b := 7168) rfl rfl)

end GapColumns
