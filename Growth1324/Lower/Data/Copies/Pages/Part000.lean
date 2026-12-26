module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 0 to 2047

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word0 : ℕ := rawNat% "raw/copies/000.bin" 2048
noncomputable def word1 : ℕ := rawNat% "raw/copies/001.bin" 2048
noncomputable def word2 : ℕ := rawNat% "raw/copies/002.bin" 2048
noncomputable def word3 : ℕ := rawNat% "raw/copies/003.bin" 2048

theorem ok0 : pageTest word0 512 = true := by decide +kernel
theorem ok1 : pageTest word1 512 = true := by decide +kernel
theorem ok2 : pageTest word2 512 = true := by decide +kernel
theorem ok3 : pageTest word3 512 = true := by decide +kernel

noncomputable def part0 : Rope := quad word0 word1 word2 word3

theorem part0_law : Law part0 2048 (first word0) (next word3 512) :=
  quad_law ok0 ok1 ok2 ok3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
