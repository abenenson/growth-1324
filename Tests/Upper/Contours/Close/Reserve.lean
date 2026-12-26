import Growth1324.Upper.Check.Contours.Close.ProductionBanks
import Growth1324.Upper.Keys.Scan.Fields

/-! Coarse column 1 differs from the packed column obtained by using reserve 6 for the last block. -/
namespace Tables
open CloseRule Word22

def leafSix (M c : TableCodec.Bank) (k m q j : ℕ) : ℕ :=
  strict (j % (2*m+1)) fun l => strict (j / (2*m+1)) fun t => natCoef M c k m t q l

theorem reserve_refused : ¬ coarseCols.getD 1 0 =
    pile 192 (fill ((2*92+1)*7) (leafSix coarseClose coarseUp 10 92 1)) 11 0 := by
  decide +kernel

end Tables
