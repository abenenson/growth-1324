import Growth1324.Upper.Check.Contours.Close.ProductionBanks

/-! One changed bit in the coarse upward table, at reserve 7, feature 21. -/
namespace Tables
open CloseRule

noncomputable def badUp : TableCodec.Bank :=
  ⟨64,131072,56,9223372036854775808,0,.leaf (coarseUpPart0 ^^^ 2^(64*(7*7+2)))⟩

theorem up_refused : ¬ coarseCols.getD 21 0 = column coarseClose badUp 10 92 11 21 := by
  decide +kernel

end Tables
