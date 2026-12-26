import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 15360 to 16383. -/

namespace GapColumns

theorem rows240 : real 240 64 = true := by decide +kernel
theorem rows241 : real 241 64 = true := by decide +kernel
theorem rows242 : real 242 64 = true := by decide +kernel
theorem rows243 : real 243 64 = true := by decide +kernel
theorem rows244 : real 244 64 = true := by decide +kernel
theorem rows245 : real 245 64 = true := by decide +kernel
theorem rows246 : real 246 64 = true := by decide +kernel
theorem rows247 : real 247 64 = true := by decide +kernel
theorem rows248 : real 248 64 = true := by decide +kernel
theorem rows249 : real 249 64 = true := by decide +kernel
theorem rows250 : real 250 64 = true := by decide +kernel
theorem rows251 : real 251 64 = true := by decide +kernel
theorem rows252 : real 252 64 = true := by decide +kernel
theorem rows253 : real 253 64 = true := by decide +kernel
theorem rows254 : real 254 64 = true := by decide +kernel
theorem rows255 : real 255 64 = true := by decide +kernel

theorem part15 : Real 15360 16384 :=
  (good_of_block rows240 (by decide) (a := 15360) (b := 15424) rfl rfl).append <|
  (good_of_block rows241 (by decide) (a := 15424) (b := 15488) rfl rfl).append <|
  (good_of_block rows242 (by decide) (a := 15488) (b := 15552) rfl rfl).append <|
  (good_of_block rows243 (by decide) (a := 15552) (b := 15616) rfl rfl).append <|
  (good_of_block rows244 (by decide) (a := 15616) (b := 15680) rfl rfl).append <|
  (good_of_block rows245 (by decide) (a := 15680) (b := 15744) rfl rfl).append <|
  (good_of_block rows246 (by decide) (a := 15744) (b := 15808) rfl rfl).append <|
  (good_of_block rows247 (by decide) (a := 15808) (b := 15872) rfl rfl).append <|
  (good_of_block rows248 (by decide) (a := 15872) (b := 15936) rfl rfl).append <|
  (good_of_block rows249 (by decide) (a := 15936) (b := 16000) rfl rfl).append <|
  (good_of_block rows250 (by decide) (a := 16000) (b := 16064) rfl rfl).append <|
  (good_of_block rows251 (by decide) (a := 16064) (b := 16128) rfl rfl).append <|
  (good_of_block rows252 (by decide) (a := 16128) (b := 16192) rfl rfl).append <|
  (good_of_block rows253 (by decide) (a := 16192) (b := 16256) rfl rfl).append <|
  (good_of_block rows254 (by decide) (a := 16256) (b := 16320) rfl rfl).append <|
  (good_of_block rows255 (by decide) (a := 16320) (b := 16384) rfl rfl)

end GapColumns
