module
meta import Growth1324.Shared.TableCommands

/-! The masks of the row test of the fine tier. -/

@[expose] public section
namespace Tables

noncomputable def fineOuts : Nat := rawNat% "raw/slots/fineOuts.bin" 5584
noncomputable def fineFlip0 : Nat := rawNat% "raw/slots/fineFlip0.bin" 5584
noncomputable def fineFlip1 : Nat := rawNat% "raw/slots/fineFlip1.bin" 5584
noncomputable def fineFlip2 : Nat := rawNat% "raw/slots/fineFlip2.bin" 5584
noncomputable def fineFlip3 : Nat := rawNat% "raw/slots/fineFlip3.bin" 5584
noncomputable def fineFlip4 : Nat := rawNat% "raw/slots/fineFlip4.bin" 5584
noncomputable def fineFlip5 : Nat := rawNat% "raw/slots/fineFlip5.bin" 5584
noncomputable def fineFlip6 : Nat := rawNat% "raw/slots/fineFlip6.bin" 5584
noncomputable def fineFlip7 : Nat := rawNat% "raw/slots/fineFlip7.bin" 5584

end Tables
