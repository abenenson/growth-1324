module
meta import Growth1324.Shared.TableCommands

/-! Labels 1 to 64, 26 numbers of 8 bytes each, as chunk 0 of the label file. -/

@[expose] public section
namespace PayInputs

noncomputable def label0 : Nat := rawNat% "raw/pay/label.bin" 1664

end PayInputs
