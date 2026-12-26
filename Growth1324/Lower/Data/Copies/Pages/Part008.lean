module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 16384 to 18431

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word32 : ℕ := rawNat% "raw/copies/032.bin" 2048
noncomputable def word33 : ℕ := rawNat% "raw/copies/033.bin" 2048
noncomputable def word34 : ℕ := rawNat% "raw/copies/034.bin" 2048
noncomputable def word35 : ℕ := rawNat% "raw/copies/035.bin" 2048

theorem ok32 : pageTest word32 512 = true := by decide +kernel
theorem ok33 : pageTest word33 512 = true := by decide +kernel
theorem ok34 : pageTest word34 512 = true := by decide +kernel
theorem ok35 : pageTest word35 512 = true := by decide +kernel

noncomputable def part8 : Rope := quad word32 word33 word34 word35

theorem part8_law : Law part8 2048 (first word32) (next word35 512) :=
  quad_law ok32 ok33 ok34 ok35 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
