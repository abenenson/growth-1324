module
meta import Growth1324.Shared.TableCommands

/-! The exact weights of both tiers, 128 bits a record with bias `2^127`.
A fine part holds 25 lanes of 160 records and a coarse part 51 lanes of 80, the last one fewer. -/

@[expose] public section
namespace FieldInputs

noncomputable def fineWeight0 : Nat := rawNat% "raw/fields/fineWeight0.bin" 8000
noncomputable def fineWeight1 : Nat := rawNat% "raw/fields/fineWeight1.bin" 8000
noncomputable def fineWeight2 : Nat := rawNat% "raw/fields/fineWeight2.bin" 8000
noncomputable def fineWeight3 : Nat := rawNat% "raw/fields/fineWeight3.bin" 8000
noncomputable def fineWeight4 : Nat := rawNat% "raw/fields/fineWeight4.bin" 8000
noncomputable def fineWeight5 : Nat := rawNat% "raw/fields/fineWeight5.bin" 8000
noncomputable def fineWeight6 : Nat := rawNat% "raw/fields/fineWeight6.bin" 7680

noncomputable def coarseWeight0 : Nat := rawNat% "raw/fields/coarseWeight0.bin" 8160
noncomputable def coarseWeight1 : Nat := rawNat% "raw/fields/coarseWeight1.bin" 6560

end FieldInputs
