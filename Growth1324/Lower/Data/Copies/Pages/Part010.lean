module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 20480 to 22527

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word40 : ℕ := rawNat% "raw/copies/040.bin" 2048
noncomputable def word41 : ℕ := rawNat% "raw/copies/041.bin" 2048
noncomputable def word42 : ℕ := rawNat% "raw/copies/042.bin" 2048
noncomputable def word43 : ℕ := rawNat% "raw/copies/043.bin" 2048

theorem ok40 : pageTest word40 512 = true := by decide +kernel
theorem ok41 : pageTest word41 512 = true := by decide +kernel
theorem ok42 : pageTest word42 512 = true := by decide +kernel
theorem ok43 : pageTest word43 512 = true := by decide +kernel

noncomputable def part10 : Rope := quad word40 word41 word42 word43

theorem part10_law : Law part10 2048 (first word40) (next word43 512) :=
  quad_law ok40 ok41 ok42 ok43 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
