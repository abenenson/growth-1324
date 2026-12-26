module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 36864 to 38911

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word72 : ℕ := rawNat% "raw/copies/072.bin" 2048
noncomputable def word73 : ℕ := rawNat% "raw/copies/073.bin" 2048
noncomputable def word74 : ℕ := rawNat% "raw/copies/074.bin" 2048
noncomputable def word75 : ℕ := rawNat% "raw/copies/075.bin" 2048

theorem ok72 : pageTest word72 512 = true := by decide +kernel
theorem ok73 : pageTest word73 512 = true := by decide +kernel
theorem ok74 : pageTest word74 512 = true := by decide +kernel
theorem ok75 : pageTest word75 512 = true := by decide +kernel

noncomputable def part18 : Rope := quad word72 word73 word74 word75

theorem part18_law : Law part18 2048 (first word72) (next word75 512) :=
  quad_law ok72 ok73 ok74 ok75 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
