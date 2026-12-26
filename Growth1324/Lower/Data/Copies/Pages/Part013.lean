module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 26624 to 28671

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word52 : ℕ := rawNat% "raw/copies/052.bin" 2048
noncomputable def word53 : ℕ := rawNat% "raw/copies/053.bin" 2048
noncomputable def word54 : ℕ := rawNat% "raw/copies/054.bin" 2048
noncomputable def word55 : ℕ := rawNat% "raw/copies/055.bin" 2048

theorem ok52 : pageTest word52 512 = true := by decide +kernel
theorem ok53 : pageTest word53 512 = true := by decide +kernel
theorem ok54 : pageTest word54 512 = true := by decide +kernel
theorem ok55 : pageTest word55 512 = true := by decide +kernel

noncomputable def part13 : Rope := quad word52 word53 word54 word55

theorem part13_law : Law part13 2048 (first word52) (next word55 512) :=
  quad_law ok52 ok53 ok54 ok55 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
