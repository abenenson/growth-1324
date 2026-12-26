module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 59392 to 59648

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word116 : ℕ := rawNat% "raw/copies/116.bin" 1028

theorem ok116 : pageTest word116 257 = true := by decide +kernel

noncomputable def part29 : Rope := .page word116

theorem part29_law : Law part29 257 (first word116) (next word116 257) :=
  page_law ok116

end Domino.Motif.Bind.Ticks.Full
