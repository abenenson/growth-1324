import Growth1324.Upper.Check.Payments.Sites.SiteBlocks

/-! The basis test on window 2, in 8 blocks of 512 sites. -/
namespace PaySites

theorem baseAt16 : baseBlock 16 = true := by decide +kernel
theorem baseAt17 : baseBlock 17 = true := by decide +kernel
theorem baseAt18 : baseBlock 18 = true := by decide +kernel
theorem baseAt19 : baseBlock 19 = true := by decide +kernel
theorem baseAt20 : baseBlock 20 = true := by decide +kernel
theorem baseAt21 : baseBlock 21 = true := by decide +kernel
theorem baseAt22 : baseBlock 22 = true := by decide +kernel
theorem baseAt23 : baseBlock 23 = true := by decide +kernel

theorem base2 : Blocks (baseBlock) 2 := by
  intro m lo hi live
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 := by omega
  exacts [baseAt16,
    baseAt17,
    baseAt18,
    baseAt19,
    baseAt20,
    baseAt21,
    baseAt22,
    baseAt23]

end PaySites
