import Growth1324.Upper.Check.Payments.Sites.SiteBlocks

/-! The basis test on window 1, in 8 blocks of 512 sites. -/
namespace PaySites

theorem baseAt8 : baseBlock 8 = true := by decide +kernel
theorem baseAt9 : baseBlock 9 = true := by decide +kernel
theorem baseAt10 : baseBlock 10 = true := by decide +kernel
theorem baseAt11 : baseBlock 11 = true := by decide +kernel
theorem baseAt12 : baseBlock 12 = true := by decide +kernel
theorem baseAt13 : baseBlock 13 = true := by decide +kernel
theorem baseAt14 : baseBlock 14 = true := by decide +kernel
theorem baseAt15 : baseBlock 15 = true := by decide +kernel

theorem base1 : Blocks (baseBlock) 1 := by
  intro m lo hi live
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
  exacts [baseAt8,
    baseAt9,
    baseAt10,
    baseAt11,
    baseAt12,
    baseAt13,
    baseAt14,
    baseAt15]

end PaySites
