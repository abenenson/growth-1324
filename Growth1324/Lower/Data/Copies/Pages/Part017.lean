module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 34816 to 36863

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word68 : ℕ := rawNat% "raw/copies/068.bin" 2048
noncomputable def word69 : ℕ := rawNat% "raw/copies/069.bin" 2048
noncomputable def word70 : ℕ := rawNat% "raw/copies/070.bin" 2048
noncomputable def word71 : ℕ := rawNat% "raw/copies/071.bin" 2048

theorem ok68 : pageTest word68 512 = true := by decide +kernel
theorem ok69 : pageTest word69 512 = true := by decide +kernel
theorem ok70 : pageTest word70 512 = true := by decide +kernel
theorem ok71 : pageTest word71 512 = true := by decide +kernel

noncomputable def part17 : Rope := quad word68 word69 word70 word71

theorem part17_law : Law part17 2048 (first word68) (next word71 512) :=
  quad_law ok68 ok69 ok70 ok71 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
