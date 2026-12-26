module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 53248 to 55295

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word104 : ℕ := rawNat% "raw/copies/104.bin" 2048
noncomputable def word105 : ℕ := rawNat% "raw/copies/105.bin" 2048
noncomputable def word106 : ℕ := rawNat% "raw/copies/106.bin" 2048
noncomputable def word107 : ℕ := rawNat% "raw/copies/107.bin" 2048

theorem ok104 : pageTest word104 512 = true := by decide +kernel
theorem ok105 : pageTest word105 512 = true := by decide +kernel
theorem ok106 : pageTest word106 512 = true := by decide +kernel
theorem ok107 : pageTest word107 512 = true := by decide +kernel

noncomputable def part26 : Rope := quad word104 word105 word106 word107

theorem part26_law : Law part26 2048 (first word104) (next word107 512) :=
  quad_law ok104 ok105 ok106 ok107 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
