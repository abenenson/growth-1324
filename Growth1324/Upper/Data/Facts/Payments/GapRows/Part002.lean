import Growth1324.Upper.Check.Payments.Columns.Gap.StoredWords

/-! The free-gap rows of sites 2048 to 3071. -/

namespace GapColumns

theorem rows32 : real 32 64 = true := by decide +kernel
theorem rows33 : real 33 64 = true := by decide +kernel
theorem rows34 : real 34 64 = true := by decide +kernel
theorem rows35 : real 35 64 = true := by decide +kernel
theorem rows36 : real 36 64 = true := by decide +kernel
theorem rows37 : real 37 64 = true := by decide +kernel
theorem rows38 : real 38 64 = true := by decide +kernel
theorem rows39 : real 39 64 = true := by decide +kernel
theorem rows40 : real 40 64 = true := by decide +kernel
theorem rows41 : real 41 64 = true := by decide +kernel
theorem rows42 : real 42 64 = true := by decide +kernel
theorem rows43 : real 43 64 = true := by decide +kernel
theorem rows44 : real 44 64 = true := by decide +kernel
theorem rows45 : real 45 64 = true := by decide +kernel
theorem rows46 : real 46 64 = true := by decide +kernel
theorem rows47 : real 47 64 = true := by decide +kernel

theorem part2 : Real 2048 3072 :=
  (good_of_block rows32 (by decide) (a := 2048) (b := 2112) rfl rfl).append <|
  (good_of_block rows33 (by decide) (a := 2112) (b := 2176) rfl rfl).append <|
  (good_of_block rows34 (by decide) (a := 2176) (b := 2240) rfl rfl).append <|
  (good_of_block rows35 (by decide) (a := 2240) (b := 2304) rfl rfl).append <|
  (good_of_block rows36 (by decide) (a := 2304) (b := 2368) rfl rfl).append <|
  (good_of_block rows37 (by decide) (a := 2368) (b := 2432) rfl rfl).append <|
  (good_of_block rows38 (by decide) (a := 2432) (b := 2496) rfl rfl).append <|
  (good_of_block rows39 (by decide) (a := 2496) (b := 2560) rfl rfl).append <|
  (good_of_block rows40 (by decide) (a := 2560) (b := 2624) rfl rfl).append <|
  (good_of_block rows41 (by decide) (a := 2624) (b := 2688) rfl rfl).append <|
  (good_of_block rows42 (by decide) (a := 2688) (b := 2752) rfl rfl).append <|
  (good_of_block rows43 (by decide) (a := 2752) (b := 2816) rfl rfl).append <|
  (good_of_block rows44 (by decide) (a := 2816) (b := 2880) rfl rfl).append <|
  (good_of_block rows45 (by decide) (a := 2880) (b := 2944) rfl rfl).append <|
  (good_of_block rows46 (by decide) (a := 2944) (b := 3008) rfl rfl).append <|
  (good_of_block rows47 (by decide) (a := 3008) (b := 3072) rfl rfl)

end GapColumns
