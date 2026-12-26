module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 51200 to 53247

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word100 : ℕ := rawNat% "raw/copies/100.bin" 2048
noncomputable def word101 : ℕ := rawNat% "raw/copies/101.bin" 2048
noncomputable def word102 : ℕ := rawNat% "raw/copies/102.bin" 2048
noncomputable def word103 : ℕ := rawNat% "raw/copies/103.bin" 2048

theorem ok100 : pageTest word100 512 = true := by decide +kernel
theorem ok101 : pageTest word101 512 = true := by decide +kernel
theorem ok102 : pageTest word102 512 = true := by decide +kernel
theorem ok103 : pageTest word103 512 = true := by decide +kernel

noncomputable def part25 : Rope := quad word100 word101 word102 word103

theorem part25_law : Law part25 2048 (first word100) (next word103 512) :=
  quad_law ok100 ok101 ok102 ok103 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
