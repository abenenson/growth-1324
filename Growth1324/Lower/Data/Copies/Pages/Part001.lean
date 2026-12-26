module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 2048 to 4095

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word4 : ℕ := rawNat% "raw/copies/004.bin" 2048
noncomputable def word5 : ℕ := rawNat% "raw/copies/005.bin" 2048
noncomputable def word6 : ℕ := rawNat% "raw/copies/006.bin" 2048
noncomputable def word7 : ℕ := rawNat% "raw/copies/007.bin" 2048

theorem ok4 : pageTest word4 512 = true := by decide +kernel
theorem ok5 : pageTest word5 512 = true := by decide +kernel
theorem ok6 : pageTest word6 512 = true := by decide +kernel
theorem ok7 : pageTest word7 512 = true := by decide +kernel

noncomputable def part1 : Rope := quad word4 word5 word6 word7

theorem part1_law : Law part1 2048 (first word4) (next word7 512) :=
  quad_law ok4 ok5 ok6 ok7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
