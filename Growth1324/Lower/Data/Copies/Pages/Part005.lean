module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 10240 to 12287

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word20 : ℕ := rawNat% "raw/copies/020.bin" 2048
noncomputable def word21 : ℕ := rawNat% "raw/copies/021.bin" 2048
noncomputable def word22 : ℕ := rawNat% "raw/copies/022.bin" 2048
noncomputable def word23 : ℕ := rawNat% "raw/copies/023.bin" 2048

theorem ok20 : pageTest word20 512 = true := by decide +kernel
theorem ok21 : pageTest word21 512 = true := by decide +kernel
theorem ok22 : pageTest word22 512 = true := by decide +kernel
theorem ok23 : pageTest word23 512 = true := by decide +kernel

noncomputable def part5 : Rope := quad word20 word21 word22 word23

theorem part5_law : Law part5 2048 (first word20) (next word23 512) :=
  quad_law ok20 ok21 ok22 ok23 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
