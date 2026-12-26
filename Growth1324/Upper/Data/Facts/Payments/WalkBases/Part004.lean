import Growth1324.Upper.Check.Payments.Sites.SiteBlocks

/-! The basis test on window 4, with 412 sites in the final block of 512 positions. -/
namespace PaySites

theorem baseAt32 : baseBlock 32 = true := by decide +kernel

theorem base4 : Blocks (baseBlock) 4 := by
  intro m lo hi live
  obtain rfl : m = 32 := by omega
  exact baseAt32

end PaySites
