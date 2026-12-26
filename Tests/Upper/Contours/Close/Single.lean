import Growth1324.Upper.Check.Contours.Close.ProductionBanks
import Tests.Upper.Contours.Close.StoredSamples

/-! The stored word of coarse site 3300 is not the rule's word for the next site. -/
namespace Tables
open CloseRule

theorem next_refused : ¬ (coarseGroupsPart100 >>> (248640*0)) % 2^248640 =
    rule coarseKit phi 3301 := by
  decide +kernel

end Tables
