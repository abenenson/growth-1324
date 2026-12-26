module
meta import Growth1324.Shared.TableCommands

/-! One stored group of close words for each tier. They serve the comparison only. -/

@[expose] public section
namespace Tables

noncomputable def fineGroupsPart100 : Nat := rawNat% "raw/close/fineGroupsPart100.bin" 124593
noncomputable def coarseGroupsPart100 : Nat := rawNat% "raw/close/coarseGroupsPart100.bin" 128205

end Tables
