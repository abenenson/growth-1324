module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 22528 to 24575

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word44 : ℕ := rawNat% "raw/copies/044.bin" 2048
noncomputable def word45 : ℕ := rawNat% "raw/copies/045.bin" 2048
noncomputable def word46 : ℕ := rawNat% "raw/copies/046.bin" 2048
noncomputable def word47 : ℕ := rawNat% "raw/copies/047.bin" 2048

theorem ok44 : pageTest word44 512 = true := by decide +kernel
theorem ok45 : pageTest word45 512 = true := by decide +kernel
theorem ok46 : pageTest word46 512 = true := by decide +kernel
theorem ok47 : pageTest word47 512 = true := by decide +kernel

noncomputable def part11 : Rope := quad word44 word45 word46 word47

theorem part11_law : Law part11 2048 (first word44) (next word47 512) :=
  quad_law ok44 ok45 ok46 ok47 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
