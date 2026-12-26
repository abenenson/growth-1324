module
meta import Growth1324.Shared.TableCommands

/-! The feature table, one bare literal per part. -/

@[expose] public section
namespace Tables

noncomputable def phiPart0 : Nat := rawNat% "raw/close/phiPart0.bin" 131072
noncomputable def phiPart1 : Nat := rawNat% "raw/close/phiPart1.bin" 131072
noncomputable def phiPart2 : Nat := rawNat% "raw/close/phiPart2.bin" 38085

end Tables
