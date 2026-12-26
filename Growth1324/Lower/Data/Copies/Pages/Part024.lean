module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 49152 to 51199

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word96 : ℕ := rawNat% "raw/copies/096.bin" 2048
noncomputable def word97 : ℕ := rawNat% "raw/copies/097.bin" 2048
noncomputable def word98 : ℕ := rawNat% "raw/copies/098.bin" 2048
noncomputable def word99 : ℕ := rawNat% "raw/copies/099.bin" 2048

theorem ok96 : pageTest word96 512 = true := by decide +kernel
theorem ok97 : pageTest word97 512 = true := by decide +kernel
theorem ok98 : pageTest word98 512 = true := by decide +kernel
theorem ok99 : pageTest word99 512 = true := by decide +kernel

noncomputable def part24 : Rope := quad word96 word97 word98 word99

theorem part24_law : Law part24 2048 (first word96) (next word99 512) :=
  quad_law ok96 ok97 ok98 ok99 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
