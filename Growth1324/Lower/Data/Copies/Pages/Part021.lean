module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 43008 to 45055

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word84 : ℕ := rawNat% "raw/copies/084.bin" 2048
noncomputable def word85 : ℕ := rawNat% "raw/copies/085.bin" 2048
noncomputable def word86 : ℕ := rawNat% "raw/copies/086.bin" 2048
noncomputable def word87 : ℕ := rawNat% "raw/copies/087.bin" 2048

theorem ok84 : pageTest word84 512 = true := by decide +kernel
theorem ok85 : pageTest word85 512 = true := by decide +kernel
theorem ok86 : pageTest word86 512 = true := by decide +kernel
theorem ok87 : pageTest word87 512 = true := by decide +kernel

noncomputable def part21 : Rope := quad word84 word85 word86 word87

theorem part21_law : Law part21 2048 (first word84) (next word87 512) :=
  quad_law ok84 ok85 ok86 ok87 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
