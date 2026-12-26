import Growth1324.Upper.Check.Contours.Close.ProductionBanks
import Tests.Upper.Contours.Close.StoredSamples

/-! The stored word of fine site 1700, all 469056 bits, against the rule. -/
namespace Tables
open CloseRule

theorem fine_site : (fineGroupsPart100 >>> (469056*0)) % 2^469056 = rule fineKit phi 1700 := by
  decide +kernel

end Tables
