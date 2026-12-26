import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 10240 to 11263. -/

namespace GapColumns

theorem rows160 : real 160 64 = true := by decide +kernel
theorem rows161 : real 161 64 = true := by decide +kernel
theorem rows162 : real 162 64 = true := by decide +kernel
theorem rows163 : real 163 64 = true := by decide +kernel
theorem rows164 : real 164 64 = true := by decide +kernel
theorem rows165 : real 165 64 = true := by decide +kernel
theorem rows166 : real 166 64 = true := by decide +kernel
theorem rows167 : real 167 64 = true := by decide +kernel
theorem rows168 : real 168 64 = true := by decide +kernel
theorem rows169 : real 169 64 = true := by decide +kernel
theorem rows170 : real 170 64 = true := by decide +kernel
theorem rows171 : real 171 64 = true := by decide +kernel
theorem rows172 : real 172 64 = true := by decide +kernel
theorem rows173 : real 173 64 = true := by decide +kernel
theorem rows174 : real 174 64 = true := by decide +kernel
theorem rows175 : real 175 64 = true := by decide +kernel

theorem part10 : Real 10240 11264 :=
  (good_of_block rows160 (by decide) (a := 10240) (b := 10304) rfl rfl).append <|
  (good_of_block rows161 (by decide) (a := 10304) (b := 10368) rfl rfl).append <|
  (good_of_block rows162 (by decide) (a := 10368) (b := 10432) rfl rfl).append <|
  (good_of_block rows163 (by decide) (a := 10432) (b := 10496) rfl rfl).append <|
  (good_of_block rows164 (by decide) (a := 10496) (b := 10560) rfl rfl).append <|
  (good_of_block rows165 (by decide) (a := 10560) (b := 10624) rfl rfl).append <|
  (good_of_block rows166 (by decide) (a := 10624) (b := 10688) rfl rfl).append <|
  (good_of_block rows167 (by decide) (a := 10688) (b := 10752) rfl rfl).append <|
  (good_of_block rows168 (by decide) (a := 10752) (b := 10816) rfl rfl).append <|
  (good_of_block rows169 (by decide) (a := 10816) (b := 10880) rfl rfl).append <|
  (good_of_block rows170 (by decide) (a := 10880) (b := 10944) rfl rfl).append <|
  (good_of_block rows171 (by decide) (a := 10944) (b := 11008) rfl rfl).append <|
  (good_of_block rows172 (by decide) (a := 11008) (b := 11072) rfl rfl).append <|
  (good_of_block rows173 (by decide) (a := 11072) (b := 11136) rfl rfl).append <|
  (good_of_block rows174 (by decide) (a := 11136) (b := 11200) rfl rfl).append <|
  (good_of_block rows175 (by decide) (a := 11200) (b := 11264) rfl rfl)

end GapColumns
