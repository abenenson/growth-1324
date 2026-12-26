import Growth1324.Upper.Check.Payments.Sites.SiteBlocks

/-! The basis test on window 3, in 8 blocks of 512 sites. -/
namespace PaySites

theorem baseAt24 : baseBlock 24 = true := by decide +kernel
theorem baseAt25 : baseBlock 25 = true := by decide +kernel
theorem baseAt26 : baseBlock 26 = true := by decide +kernel
theorem baseAt27 : baseBlock 27 = true := by decide +kernel
theorem baseAt28 : baseBlock 28 = true := by decide +kernel
theorem baseAt29 : baseBlock 29 = true := by decide +kernel
theorem baseAt30 : baseBlock 30 = true := by decide +kernel
theorem baseAt31 : baseBlock 31 = true := by decide +kernel

theorem base3 : Blocks (baseBlock) 3 := by
  intro m lo hi live
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 := by omega
  exacts [baseAt24,
    baseAt25,
    baseAt26,
    baseAt27,
    baseAt28,
    baseAt29,
    baseAt30,
    baseAt31]

end PaySites
