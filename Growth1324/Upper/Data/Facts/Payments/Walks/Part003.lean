import Growth1324.Upper.Check.Payments.Sites.SiteBlocks

/-! The walk test on window 3, in 8 blocks of 512 sites. -/
namespace PaySites

theorem walkAt24 : walkBlock bank 24 = true := by decide +kernel
theorem walkAt25 : walkBlock bank 25 = true := by decide +kernel
theorem walkAt26 : walkBlock bank 26 = true := by decide +kernel
theorem walkAt27 : walkBlock bank 27 = true := by decide +kernel
theorem walkAt28 : walkBlock bank 28 = true := by decide +kernel
theorem walkAt29 : walkBlock bank 29 = true := by decide +kernel
theorem walkAt30 : walkBlock bank 30 = true := by decide +kernel
theorem walkAt31 : walkBlock bank 31 = true := by decide +kernel

theorem walk3 : Blocks (walkBlock bank) 3 := by
  intro m lo hi live
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 := by omega
  exacts [walkAt24,
    walkAt25,
    walkAt26,
    walkAt27,
    walkAt28,
    walkAt29,
    walkAt30,
    walkAt31]

end PaySites
