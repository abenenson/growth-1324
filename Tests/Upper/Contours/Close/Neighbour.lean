import Growth1324.Upper.Check.Contours.Close.ProductionBanks
import Tests.Upper.Contours.Close.StoredSamples

/-! The stored word of fine site 1700 is not the rule's word for the next site. -/
namespace Tables
open CloseRule

theorem neighbour : ¬ (fineGroupsPart100 >>> (469056*0)) % 2^469056 = rule fineKit phi 1701 := by
  decide +kernel

end Tables
