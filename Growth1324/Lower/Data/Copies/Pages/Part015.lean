module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 30720 to 32767

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word60 : ℕ := rawNat% "raw/copies/060.bin" 2048
noncomputable def word61 : ℕ := rawNat% "raw/copies/061.bin" 2048
noncomputable def word62 : ℕ := rawNat% "raw/copies/062.bin" 2048
noncomputable def word63 : ℕ := rawNat% "raw/copies/063.bin" 2048

theorem ok60 : pageTest word60 512 = true := by decide +kernel
theorem ok61 : pageTest word61 512 = true := by decide +kernel
theorem ok62 : pageTest word62 512 = true := by decide +kernel
theorem ok63 : pageTest word63 512 = true := by decide +kernel

noncomputable def part15 : Rope := quad word60 word61 word62 word63

theorem part15_law : Law part15 2048 (first word60) (next word63 512) :=
  quad_law ok60 ok61 ok62 ok63 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
