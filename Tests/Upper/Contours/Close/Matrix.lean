import Growth1324.Upper.Check.Contours.Close.ProductionBanks

/-! One changed bit in the coarse close matrix, at lane 3, reserve 2, feature 5. -/
namespace Tables
open CloseRule

noncomputable def badClose : TableCodec.Bank :=
  ⟨128,65536,7360,170141183460469231731687303715884105728,0,
    .leaf (coarseClosePart0 ^^^ 2^(128*(8*10*3+(10*2+5))))⟩

theorem close_refused : ¬ coarseCols.getD 5 0 = column badClose coarseUp 10 92 11 5 := by
  decide +kernel

end Tables
