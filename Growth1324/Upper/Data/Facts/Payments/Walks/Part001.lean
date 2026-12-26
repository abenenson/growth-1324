import Growth1324.Upper.Check.Payments.Sites.SiteBlocks

/-! The walk test on window 1, in 8 blocks of 512 sites. -/
namespace PaySites

theorem walkAt8 : walkBlock bank 8 = true := by decide +kernel
theorem walkAt9 : walkBlock bank 9 = true := by decide +kernel
theorem walkAt10 : walkBlock bank 10 = true := by decide +kernel
theorem walkAt11 : walkBlock bank 11 = true := by decide +kernel
theorem walkAt12 : walkBlock bank 12 = true := by decide +kernel
theorem walkAt13 : walkBlock bank 13 = true := by decide +kernel
theorem walkAt14 : walkBlock bank 14 = true := by decide +kernel
theorem walkAt15 : walkBlock bank 15 = true := by decide +kernel

theorem walk1 : Blocks (walkBlock bank) 1 := by
  intro m lo hi live
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
  exacts [walkAt8,
    walkAt9,
    walkAt10,
    walkAt11,
    walkAt12,
    walkAt13,
    walkAt14,
    walkAt15]

end PaySites
