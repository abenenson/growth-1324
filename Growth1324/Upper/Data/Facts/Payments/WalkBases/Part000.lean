import Growth1324.Upper.Check.Payments.Sites.SiteBlocks

/-! The basis test on window 0, in 8 blocks of 512 sites. -/
namespace PaySites

theorem baseAt0 : baseBlock 0 = true := by decide +kernel
theorem baseAt1 : baseBlock 1 = true := by decide +kernel
theorem baseAt2 : baseBlock 2 = true := by decide +kernel
theorem baseAt3 : baseBlock 3 = true := by decide +kernel
theorem baseAt4 : baseBlock 4 = true := by decide +kernel
theorem baseAt5 : baseBlock 5 = true := by decide +kernel
theorem baseAt6 : baseBlock 6 = true := by decide +kernel
theorem baseAt7 : baseBlock 7 = true := by decide +kernel

theorem base0 : Blocks (baseBlock) 0 := by
  intro m lo hi live
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  exacts [baseAt0,
    baseAt1,
    baseAt2,
    baseAt3,
    baseAt4,
    baseAt5,
    baseAt6,
    baseAt7]

end PaySites
