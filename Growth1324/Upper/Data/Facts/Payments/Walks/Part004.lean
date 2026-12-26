import Growth1324.Upper.Check.Payments.Sites.SiteBlocks

/-! The walk test on window 4, with 412 sites in the final block of 512 positions. -/
namespace PaySites

theorem walkAt32 : walkBlock bank 32 = true := by decide +kernel

theorem walk4 : Blocks (walkBlock bank) 4 := by
  intro m lo hi live
  obtain rfl : m = 32 := by omega
  exact walkAt32

end PaySites
