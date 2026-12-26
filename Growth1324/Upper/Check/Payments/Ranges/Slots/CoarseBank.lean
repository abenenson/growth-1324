import Growth1324.Upper.Check.Payments.Ranges.Slots.TierConstants
import Growth1324.Upper.Data.Ranges.Coarse.Matrix
import Growth1324.Upper.Check.Contours.Close.ProductionBanks

/-! The coarse direct bank in lanes of 64 KiB at most and its
packed constants. -/
namespace Tables
open PayTab (Tab)
open CloseRule PriceSlots

noncomputable def coarseDirectTree : Tab ℕ :=
  .node (.leaf coarseDirect0) (.leaf coarseDirect1)

noncomputable def coarseLanes : TableCodec.Bank := ⟨128,3840,7360,170141183460469231731687303715884105728,1,coarseDirectTree⟩

noncomputable def coarseLane (l : ℕ) : ℕ := record (coarseDirectTree.get 0 1) 80 48 l

noncomputable def coarseEven : List ℕ :=
  [coarseCol0x0, coarseCol0x1, coarseCol0x2, coarseCol0x3, coarseCol0x4, coarseCol0x5,
   coarseCol0x6, coarseCol0x7, coarseCol0x8, coarseCol0x9]

noncomputable def coarseOdd : List ℕ :=
  [coarseCol1x0, coarseCol1x1, coarseCol1x2, coarseCol1x3, coarseCol1x4, coarseCol1x5,
   coarseCol1x6, coarseCol1x7, coarseCol1x8, coarseCol1x9]

noncomputable def coarseHalf0 : Half := ⟨kitOf coarseEven coarseFix0 coarseWide,coarseKeep0,coarsePlus0⟩
noncomputable def coarseHalf1 : Half := ⟨kitOf coarseOdd coarseFix1 coarseWide,coarseKeep1,coarsePlus1⟩

end Tables
