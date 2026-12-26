import Growth1324.Upper.Check.Payments.Sites.SiteBlocks

/-! The walk test on window 0, in 8 blocks of 512 sites. -/
namespace PaySites

theorem walkAt0 : walkBlock bank 0 = true := by decide +kernel
theorem walkAt1 : walkBlock bank 1 = true := by decide +kernel
theorem walkAt2 : walkBlock bank 2 = true := by decide +kernel
theorem walkAt3 : walkBlock bank 3 = true := by decide +kernel
theorem walkAt4 : walkBlock bank 4 = true := by decide +kernel
theorem walkAt5 : walkBlock bank 5 = true := by decide +kernel
theorem walkAt6 : walkBlock bank 6 = true := by decide +kernel
theorem walkAt7 : walkBlock bank 7 = true := by decide +kernel

theorem walk0 : Blocks (walkBlock bank) 0 := by
  intro m lo hi live
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  exacts [walkAt0,
    walkAt1,
    walkAt2,
    walkAt3,
    walkAt4,
    walkAt5,
    walkAt6,
    walkAt7]

end PaySites
