import Growth1324.Upper.Check.Payments.Sites.SiteBlocks

/-! The walk test on window 2, in 8 blocks of 512 sites. -/
namespace PaySites

theorem walkAt16 : walkBlock bank 16 = true := by decide +kernel
theorem walkAt17 : walkBlock bank 17 = true := by decide +kernel
theorem walkAt18 : walkBlock bank 18 = true := by decide +kernel
theorem walkAt19 : walkBlock bank 19 = true := by decide +kernel
theorem walkAt20 : walkBlock bank 20 = true := by decide +kernel
theorem walkAt21 : walkBlock bank 21 = true := by decide +kernel
theorem walkAt22 : walkBlock bank 22 = true := by decide +kernel
theorem walkAt23 : walkBlock bank 23 = true := by decide +kernel

theorem walk2 : Blocks (walkBlock bank) 2 := by
  intro m lo hi live
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 := by omega
  exacts [walkAt16,
    walkAt17,
    walkAt18,
    walkAt19,
    walkAt20,
    walkAt21,
    walkAt22,
    walkAt23]

end PaySites
