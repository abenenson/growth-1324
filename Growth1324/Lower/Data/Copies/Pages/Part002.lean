module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 4096 to 6143

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word8 : ℕ := rawNat% "raw/copies/008.bin" 2048
noncomputable def word9 : ℕ := rawNat% "raw/copies/009.bin" 2048
noncomputable def word10 : ℕ := rawNat% "raw/copies/010.bin" 2048
noncomputable def word11 : ℕ := rawNat% "raw/copies/011.bin" 2048

theorem ok8 : pageTest word8 512 = true := by decide +kernel
theorem ok9 : pageTest word9 512 = true := by decide +kernel
theorem ok10 : pageTest word10 512 = true := by decide +kernel
theorem ok11 : pageTest word11 512 = true := by decide +kernel

noncomputable def part2 : Rope := quad word8 word9 word10 word11

theorem part2_law : Law part2 2048 (first word8) (next word11 512) :=
  quad_law ok8 ok9 ok10 ok11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
