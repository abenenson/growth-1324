import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 11264 to 12287. -/

namespace GapColumns

theorem rows176 : real 176 64 = true := by decide +kernel
theorem rows177 : real 177 64 = true := by decide +kernel
theorem rows178 : real 178 64 = true := by decide +kernel
theorem rows179 : real 179 64 = true := by decide +kernel
theorem rows180 : real 180 64 = true := by decide +kernel
theorem rows181 : real 181 64 = true := by decide +kernel
theorem rows182 : real 182 64 = true := by decide +kernel
theorem rows183 : real 183 64 = true := by decide +kernel
theorem rows184 : real 184 64 = true := by decide +kernel
theorem rows185 : real 185 64 = true := by decide +kernel
theorem rows186 : real 186 64 = true := by decide +kernel
theorem rows187 : real 187 64 = true := by decide +kernel
theorem rows188 : real 188 64 = true := by decide +kernel
theorem rows189 : real 189 64 = true := by decide +kernel
theorem rows190 : real 190 64 = true := by decide +kernel
theorem rows191 : real 191 64 = true := by decide +kernel

theorem part11 : Real 11264 12288 :=
  (good_of_block rows176 (by decide) (a := 11264) (b := 11328) rfl rfl).append <|
  (good_of_block rows177 (by decide) (a := 11328) (b := 11392) rfl rfl).append <|
  (good_of_block rows178 (by decide) (a := 11392) (b := 11456) rfl rfl).append <|
  (good_of_block rows179 (by decide) (a := 11456) (b := 11520) rfl rfl).append <|
  (good_of_block rows180 (by decide) (a := 11520) (b := 11584) rfl rfl).append <|
  (good_of_block rows181 (by decide) (a := 11584) (b := 11648) rfl rfl).append <|
  (good_of_block rows182 (by decide) (a := 11648) (b := 11712) rfl rfl).append <|
  (good_of_block rows183 (by decide) (a := 11712) (b := 11776) rfl rfl).append <|
  (good_of_block rows184 (by decide) (a := 11776) (b := 11840) rfl rfl).append <|
  (good_of_block rows185 (by decide) (a := 11840) (b := 11904) rfl rfl).append <|
  (good_of_block rows186 (by decide) (a := 11904) (b := 11968) rfl rfl).append <|
  (good_of_block rows187 (by decide) (a := 11968) (b := 12032) rfl rfl).append <|
  (good_of_block rows188 (by decide) (a := 12032) (b := 12096) rfl rfl).append <|
  (good_of_block rows189 (by decide) (a := 12096) (b := 12160) rfl rfl).append <|
  (good_of_block rows190 (by decide) (a := 12160) (b := 12224) rfl rfl).append <|
  (good_of_block rows191 (by decide) (a := 12224) (b := 12288) rfl rfl)

end GapColumns
