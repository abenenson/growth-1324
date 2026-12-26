module
meta import Growth1324.Shared.TableCommands

/-! The masks of the row test of the coarse tier. -/

@[expose] public section
namespace Tables

noncomputable def coarseOuts : Nat := rawNat% "raw/slots/coarseOuts.bin" 2960
noncomputable def coarseFlip0 : Nat := rawNat% "raw/slots/coarseFlip0.bin" 2960
noncomputable def coarseFlip1 : Nat := rawNat% "raw/slots/coarseFlip1.bin" 2960
noncomputable def coarseFlip2 : Nat := rawNat% "raw/slots/coarseFlip2.bin" 2960
noncomputable def coarseFlip3 : Nat := rawNat% "raw/slots/coarseFlip3.bin" 2960
noncomputable def coarseFlip4 : Nat := rawNat% "raw/slots/coarseFlip4.bin" 2960
noncomputable def coarseFlip5 : Nat := rawNat% "raw/slots/coarseFlip5.bin" 2960
noncomputable def coarseFlip6 : Nat := rawNat% "raw/slots/coarseFlip6.bin" 2960

end Tables
