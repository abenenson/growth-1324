import Growth1324.Upper.Check.Payments.Ranges.Slots.TierConstants
import Growth1324.Upper.Data.Ranges.Fine.Matrix
import Growth1324.Upper.Check.Contours.Close.ProductionBanks

/-! The fine direct bank in lanes of 64 KiB at most and its
packed constants. -/
namespace Tables
open PayTab (Tab)
open CloseRule PriceSlots

noncomputable def fineDirectTree : Tab ℕ :=
  .node (.node (.node (.leaf fineDirect0) (.leaf fineDirect1)) (.node (.leaf fineDirect2) (.leaf
   fineDirect3))) (.node (.node (.leaf fineDirect4) (.leaf fineDirect5)) (.node (.leaf
   fineDirect6) (.leaf 0)))

noncomputable def fineLanes : TableCodec.Bank := ⟨128,4000,27840,170141183460469231731687303715884105728,3,fineDirectTree⟩

noncomputable def fineLane (l : ℕ) : ℕ := record (fineDirectTree.get 0 3) 160 25 l

noncomputable def fineEven : List ℕ :=
  [fineCol0x0, fineCol0x1, fineCol0x2, fineCol0x3, fineCol0x4, fineCol0x5, fineCol0x6,
   fineCol0x7, fineCol0x8, fineCol0x9, fineCol0x10, fineCol0x11, fineCol0x12, fineCol0x13,
   fineCol0x14, fineCol0x15, fineCol0x16, fineCol0x17, fineCol0x18, fineCol0x19]

noncomputable def fineOdd : List ℕ :=
  [fineCol1x0, fineCol1x1, fineCol1x2, fineCol1x3, fineCol1x4, fineCol1x5, fineCol1x6,
   fineCol1x7, fineCol1x8, fineCol1x9, fineCol1x10, fineCol1x11, fineCol1x12, fineCol1x13,
   fineCol1x14, fineCol1x15, fineCol1x16, fineCol1x17, fineCol1x18, fineCol1x19]

noncomputable def fineHalf0 : Half := ⟨kitOf fineEven fineFix0 fineWide,fineKeep0,finePlus0⟩
noncomputable def fineHalf1 : Half := ⟨kitOf fineOdd fineFix1 fineWide,fineKeep1,finePlus1⟩

end Tables
