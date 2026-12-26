import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 14336 to 15359. -/

namespace GapColumns

theorem rows224 : real 224 64 = true := by decide +kernel
theorem rows225 : real 225 64 = true := by decide +kernel
theorem rows226 : real 226 64 = true := by decide +kernel
theorem rows227 : real 227 64 = true := by decide +kernel
theorem rows228 : real 228 64 = true := by decide +kernel
theorem rows229 : real 229 64 = true := by decide +kernel
theorem rows230 : real 230 64 = true := by decide +kernel
theorem rows231 : real 231 64 = true := by decide +kernel
theorem rows232 : real 232 64 = true := by decide +kernel
theorem rows233 : real 233 64 = true := by decide +kernel
theorem rows234 : real 234 64 = true := by decide +kernel
theorem rows235 : real 235 64 = true := by decide +kernel
theorem rows236 : real 236 64 = true := by decide +kernel
theorem rows237 : real 237 64 = true := by decide +kernel
theorem rows238 : real 238 64 = true := by decide +kernel
theorem rows239 : real 239 64 = true := by decide +kernel

theorem part14 : Real 14336 15360 :=
  (good_of_block rows224 (by decide) (a := 14336) (b := 14400) rfl rfl).append <|
  (good_of_block rows225 (by decide) (a := 14400) (b := 14464) rfl rfl).append <|
  (good_of_block rows226 (by decide) (a := 14464) (b := 14528) rfl rfl).append <|
  (good_of_block rows227 (by decide) (a := 14528) (b := 14592) rfl rfl).append <|
  (good_of_block rows228 (by decide) (a := 14592) (b := 14656) rfl rfl).append <|
  (good_of_block rows229 (by decide) (a := 14656) (b := 14720) rfl rfl).append <|
  (good_of_block rows230 (by decide) (a := 14720) (b := 14784) rfl rfl).append <|
  (good_of_block rows231 (by decide) (a := 14784) (b := 14848) rfl rfl).append <|
  (good_of_block rows232 (by decide) (a := 14848) (b := 14912) rfl rfl).append <|
  (good_of_block rows233 (by decide) (a := 14912) (b := 14976) rfl rfl).append <|
  (good_of_block rows234 (by decide) (a := 14976) (b := 15040) rfl rfl).append <|
  (good_of_block rows235 (by decide) (a := 15040) (b := 15104) rfl rfl).append <|
  (good_of_block rows236 (by decide) (a := 15104) (b := 15168) rfl rfl).append <|
  (good_of_block rows237 (by decide) (a := 15168) (b := 15232) rfl rfl).append <|
  (good_of_block rows238 (by decide) (a := 15232) (b := 15296) rfl rfl).append <|
  (good_of_block rows239 (by decide) (a := 15296) (b := 15360) rfl rfl)

end GapColumns
