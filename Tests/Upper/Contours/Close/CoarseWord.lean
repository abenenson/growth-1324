import Growth1324.Upper.Check.Contours.Close.ProductionBanks
import Tests.Upper.Contours.Close.StoredSamples

/-! The stored word of coarse site 3300, all 248640 bits, against the rule. -/
namespace Tables
open CloseRule

theorem coarse_site : (coarseGroupsPart100 >>> (248640*0)) % 2^248640 = rule coarseKit phi 3300 := by
  decide +kernel

end Tables
