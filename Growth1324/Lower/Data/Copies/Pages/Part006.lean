module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 12288 to 14335

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word24 : ℕ := rawNat% "raw/copies/024.bin" 2048
noncomputable def word25 : ℕ := rawNat% "raw/copies/025.bin" 2048
noncomputable def word26 : ℕ := rawNat% "raw/copies/026.bin" 2048
noncomputable def word27 : ℕ := rawNat% "raw/copies/027.bin" 2048

theorem ok24 : pageTest word24 512 = true := by decide +kernel
theorem ok25 : pageTest word25 512 = true := by decide +kernel
theorem ok26 : pageTest word26 512 = true := by decide +kernel
theorem ok27 : pageTest word27 512 = true := by decide +kernel

noncomputable def part6 : Rope := quad word24 word25 word26 word27

theorem part6_law : Law part6 2048 (first word24) (next word27 512) :=
  quad_law ok24 ok25 ok26 ok27 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
