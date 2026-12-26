module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 47104 to 49151

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word92 : ℕ := rawNat% "raw/copies/092.bin" 2048
noncomputable def word93 : ℕ := rawNat% "raw/copies/093.bin" 2048
noncomputable def word94 : ℕ := rawNat% "raw/copies/094.bin" 2048
noncomputable def word95 : ℕ := rawNat% "raw/copies/095.bin" 2048

theorem ok92 : pageTest word92 512 = true := by decide +kernel
theorem ok93 : pageTest word93 512 = true := by decide +kernel
theorem ok94 : pageTest word94 512 = true := by decide +kernel
theorem ok95 : pageTest word95 512 = true := by decide +kernel

noncomputable def part23 : Rope := quad word92 word93 word94 word95

theorem part23_law : Law part23 2048 (first word92) (next word95 512) :=
  quad_law ok92 ok93 ok94 ok95 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
