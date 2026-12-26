module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 8192 to 10239

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word16 : ℕ := rawNat% "raw/copies/016.bin" 2048
noncomputable def word17 : ℕ := rawNat% "raw/copies/017.bin" 2048
noncomputable def word18 : ℕ := rawNat% "raw/copies/018.bin" 2048
noncomputable def word19 : ℕ := rawNat% "raw/copies/019.bin" 2048

theorem ok16 : pageTest word16 512 = true := by decide +kernel
theorem ok17 : pageTest word17 512 = true := by decide +kernel
theorem ok18 : pageTest word18 512 = true := by decide +kernel
theorem ok19 : pageTest word19 512 = true := by decide +kernel

noncomputable def part4 : Rope := quad word16 word17 word18 word19

theorem part4_law : Law part4 2048 (first word16) (next word19 512) :=
  quad_law ok16 ok17 ok18 ok19 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
