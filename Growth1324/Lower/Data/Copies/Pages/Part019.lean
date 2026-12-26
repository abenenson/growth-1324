module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 38912 to 40959

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word76 : ℕ := rawNat% "raw/copies/076.bin" 2048
noncomputable def word77 : ℕ := rawNat% "raw/copies/077.bin" 2048
noncomputable def word78 : ℕ := rawNat% "raw/copies/078.bin" 2048
noncomputable def word79 : ℕ := rawNat% "raw/copies/079.bin" 2048

theorem ok76 : pageTest word76 512 = true := by decide +kernel
theorem ok77 : pageTest word77 512 = true := by decide +kernel
theorem ok78 : pageTest word78 512 = true := by decide +kernel
theorem ok79 : pageTest word79 512 = true := by decide +kernel

noncomputable def part19 : Rope := quad word76 word77 word78 word79

theorem part19_law : Law part19 2048 (first word76) (next word79 512) :=
  quad_law ok76 ok77 ok78 ok79 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
