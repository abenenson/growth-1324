module
meta import Growth1324.Shared.TableCommands

/-! The four packed constants of the coarse plan. -/

@[expose] public section
namespace FoldTables

noncomputable def coarseOffsets : Nat := rawNat% "raw/fold/coarseOffsets.bin" 4440
noncomputable def coarseMask : Nat := rawNat% "raw/fold/coarseMask.bin" 4440
noncomputable def coarseRoot : Nat := rawNat% "raw/fold/coarseRoot.bin" 4440
noncomputable def coarseBlank : Nat := rawNat% "raw/fold/coarseBlank.bin" 555

end FoldTables
