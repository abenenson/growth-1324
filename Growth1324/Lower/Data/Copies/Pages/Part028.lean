module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 57344 to 59391

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word112 : ℕ := rawNat% "raw/copies/112.bin" 2048
noncomputable def word113 : ℕ := rawNat% "raw/copies/113.bin" 2048
noncomputable def word114 : ℕ := rawNat% "raw/copies/114.bin" 2048
noncomputable def word115 : ℕ := rawNat% "raw/copies/115.bin" 2048

theorem ok112 : pageTest word112 512 = true := by decide +kernel
theorem ok113 : pageTest word113 512 = true := by decide +kernel
theorem ok114 : pageTest word114 512 = true := by decide +kernel
theorem ok115 : pageTest word115 512 = true := by decide +kernel

noncomputable def part28 : Rope := quad word112 word113 word114 word115

theorem part28_law : Law part28 2048 (first word112) (next word115 512) :=
  quad_law ok112 ok113 ok114 ok115 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
