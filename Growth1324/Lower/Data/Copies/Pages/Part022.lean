module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 45056 to 47103

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word88 : ℕ := rawNat% "raw/copies/088.bin" 2048
noncomputable def word89 : ℕ := rawNat% "raw/copies/089.bin" 2048
noncomputable def word90 : ℕ := rawNat% "raw/copies/090.bin" 2048
noncomputable def word91 : ℕ := rawNat% "raw/copies/091.bin" 2048

theorem ok88 : pageTest word88 512 = true := by decide +kernel
theorem ok89 : pageTest word89 512 = true := by decide +kernel
theorem ok90 : pageTest word90 512 = true := by decide +kernel
theorem ok91 : pageTest word91 512 = true := by decide +kernel

noncomputable def part22 : Rope := quad word88 word89 word90 word91

theorem part22_law : Law part22 2048 (first word88) (next word91 512) :=
  quad_law ok88 ok89 ok90 ok91 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
