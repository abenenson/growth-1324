module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 40960 to 43007

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word80 : ℕ := rawNat% "raw/copies/080.bin" 2048
noncomputable def word81 : ℕ := rawNat% "raw/copies/081.bin" 2048
noncomputable def word82 : ℕ := rawNat% "raw/copies/082.bin" 2048
noncomputable def word83 : ℕ := rawNat% "raw/copies/083.bin" 2048

theorem ok80 : pageTest word80 512 = true := by decide +kernel
theorem ok81 : pageTest word81 512 = true := by decide +kernel
theorem ok82 : pageTest word82 512 = true := by decide +kernel
theorem ok83 : pageTest word83 512 = true := by decide +kernel

noncomputable def part20 : Rope := quad word80 word81 word82 word83

theorem part20_law : Law part20 2048 (first word80) (next word83 512) :=
  quad_law ok80 ok81 ok82 ok83 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
