import Growth1324.Upper.Check.Contours.Close.ProductionBanks

/-! Damaged correction word and damaged word of ones. -/
namespace Tables
open CloseRule

/-- One bit of the correction word. -/
theorem fix_refused : ¬ (coarseFix ^^^ 2^(192*700)) +
    2^42 * dot (fun _ => 1) (fun q => coarseCols.getD q 0) 26 = start 92 11 := by
  decide +kernel

/-- A missing lane in the word of ones. -/
theorem rep_refused : ¬ (coarseRep-1)*(2^192-1) = 2^(192*((2*92+1)*7))-1 := by
  decide +kernel

end Tables
