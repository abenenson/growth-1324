module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 6144 to 8191

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word12 : ℕ := rawNat% "raw/copies/012.bin" 2048
noncomputable def word13 : ℕ := rawNat% "raw/copies/013.bin" 2048
noncomputable def word14 : ℕ := rawNat% "raw/copies/014.bin" 2048
noncomputable def word15 : ℕ := rawNat% "raw/copies/015.bin" 2048

theorem ok12 : pageTest word12 512 = true := by decide +kernel
theorem ok13 : pageTest word13 512 = true := by decide +kernel
theorem ok14 : pageTest word14 512 = true := by decide +kernel
theorem ok15 : pageTest word15 512 = true := by decide +kernel

noncomputable def part3 : Rope := quad word12 word13 word14 word15

theorem part3_law : Law part3 2048 (first word12) (next word15 512) :=
  quad_law ok12 ok13 ok14 ok15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
