import Growth1324.Upper.Check.Contours.Close.ProductionBanks
import Tests.Upper.Contours.Close.StoredSamples

/-! One changed bit in feature 0 of fine site 1700. -/
namespace Tables
open CloseRule

noncomputable def badPhi : TableCodec.Bank :=
  ⟨44,190650,436696,0,2,.node (.node (.leaf (phiPart0 ^^^ 2^(44*(26*1700)))) (.leaf phiPart1))
    (.node (.leaf phiPart2) (.leaf 0))⟩

theorem feature_refused : ¬ (fineGroupsPart100 >>> (469056*0)) % 2^469056 =
    rule fineKit badPhi 1700 := by
  decide +kernel

end Tables
