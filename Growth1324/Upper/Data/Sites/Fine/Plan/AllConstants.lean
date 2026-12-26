module
meta import Growth1324.Shared.TableCommands

/-! The four packed constants of the fine plan. -/

@[expose] public section
namespace WalkTables

noncomputable def fineOffsets : Nat := rawNat% "raw/walk/fineOffsets.bin" 8376
noncomputable def fineMask : Nat := rawNat% "raw/walk/fineMask.bin" 8376
noncomputable def fineRoot : Nat := rawNat% "raw/walk/fineRoot.bin" 8376
noncomputable def fineBlank : Nat := rawNat% "raw/walk/fineBlank.bin" 1047

end WalkTables
