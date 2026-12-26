module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 32768 to 34815

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word64 : ℕ := rawNat% "raw/copies/064.bin" 2048
noncomputable def word65 : ℕ := rawNat% "raw/copies/065.bin" 2048
noncomputable def word66 : ℕ := rawNat% "raw/copies/066.bin" 2048
noncomputable def word67 : ℕ := rawNat% "raw/copies/067.bin" 2048

theorem ok64 : pageTest word64 512 = true := by decide +kernel
theorem ok65 : pageTest word65 512 = true := by decide +kernel
theorem ok66 : pageTest word66 512 = true := by decide +kernel
theorem ok67 : pageTest word67 512 = true := by decide +kernel

noncomputable def part16 : Rope := quad word64 word65 word66 word67

theorem part16_law : Law part16 2048 (first word64) (next word67 512) :=
  quad_law ok64 ok65 ok66 ok67 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
