module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 24576 to 26623

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word48 : ℕ := rawNat% "raw/copies/048.bin" 2048
noncomputable def word49 : ℕ := rawNat% "raw/copies/049.bin" 2048
noncomputable def word50 : ℕ := rawNat% "raw/copies/050.bin" 2048
noncomputable def word51 : ℕ := rawNat% "raw/copies/051.bin" 2048

theorem ok48 : pageTest word48 512 = true := by decide +kernel
theorem ok49 : pageTest word49 512 = true := by decide +kernel
theorem ok50 : pageTest word50 512 = true := by decide +kernel
theorem ok51 : pageTest word51 512 = true := by decide +kernel

noncomputable def part12 : Rope := quad word48 word49 word50 word51

theorem part12_law : Law part12 2048 (first word48) (next word51 512) :=
  quad_law ok48 ok49 ok50 ok51 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
