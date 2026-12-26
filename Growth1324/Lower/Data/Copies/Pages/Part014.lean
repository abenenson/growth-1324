module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 28672 to 30719

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word56 : ℕ := rawNat% "raw/copies/056.bin" 2048
noncomputable def word57 : ℕ := rawNat% "raw/copies/057.bin" 2048
noncomputable def word58 : ℕ := rawNat% "raw/copies/058.bin" 2048
noncomputable def word59 : ℕ := rawNat% "raw/copies/059.bin" 2048

theorem ok56 : pageTest word56 512 = true := by decide +kernel
theorem ok57 : pageTest word57 512 = true := by decide +kernel
theorem ok58 : pageTest word58 512 = true := by decide +kernel
theorem ok59 : pageTest word59 512 = true := by decide +kernel

noncomputable def part14 : Rope := quad word56 word57 word58 word59

theorem part14_law : Law part14 2048 (first word56) (next word59 512) :=
  quad_law ok56 ok57 ok58 ok59 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
