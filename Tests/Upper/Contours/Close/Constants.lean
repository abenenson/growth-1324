import Growth1324.Upper.Check.Contours.Close.ProductionBanks
import Tests.Upper.Contours.Close.StoredSamples

/-! Damaged packed constants against the stored word of coarse site 3300. -/
namespace Tables
open CloseRule

/-- Without the correction for the coefficient bias. -/
theorem ones_refused : ¬ (coarseGroupsPart100 >>> (248640*0)) % 2^248640 =
    rule ⟨coarseCols,coarseFix,0,(2^60-1)*coarseRep,(2^161-2^131)*coarseRep⟩ phi 3300 := by
  decide +kernel

/-- With a mask that is one bit short. -/
theorem mask_refused : ¬ (coarseGroupsPart100 >>> (248640*0)) % 2^248640 =
    rule ⟨coarseCols,coarseFix,2^127*coarseRep,(2^59-1)*coarseRep,(2^161-2^131)*coarseRep⟩
      phi 3300 := by
  decide +kernel

/-- Without the step from the shifted bias to the bias of the plan. -/
theorem lift_refused : ¬ (coarseGroupsPart100 >>> (248640*0)) % 2^248640 =
    rule ⟨coarseCols,coarseFix,2^127*coarseRep,(2^60-1)*coarseRep,0⟩ phi 3300 := by
  decide +kernel

/-- With the constants of the other tier. -/
theorem tier_refused : ¬ (coarseGroupsPart100 >>> (248640*0)) % 2^248640 =
    rule fineKit phi 3300 := by
  decide +kernel

end Tables
