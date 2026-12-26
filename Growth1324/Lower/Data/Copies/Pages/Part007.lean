module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 14336 to 16383

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word28 : ℕ := rawNat% "raw/copies/028.bin" 2048
noncomputable def word29 : ℕ := rawNat% "raw/copies/029.bin" 2048
noncomputable def word30 : ℕ := rawNat% "raw/copies/030.bin" 2048
noncomputable def word31 : ℕ := rawNat% "raw/copies/031.bin" 2048

theorem ok28 : pageTest word28 512 = true := by decide +kernel
theorem ok29 : pageTest word29 512 = true := by decide +kernel
theorem ok30 : pageTest word30 512 = true := by decide +kernel
theorem ok31 : pageTest word31 512 = true := by decide +kernel

noncomputable def part7 : Rope := quad word28 word29 word30 word31

theorem part7_law : Law part7 2048 (first word28) (next word31 512) :=
  quad_law ok28 ok29 ok30 ok31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
