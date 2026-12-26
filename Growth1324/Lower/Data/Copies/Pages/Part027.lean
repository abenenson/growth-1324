module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 55296 to 57343

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word108 : ℕ := rawNat% "raw/copies/108.bin" 2048
noncomputable def word109 : ℕ := rawNat% "raw/copies/109.bin" 2048
noncomputable def word110 : ℕ := rawNat% "raw/copies/110.bin" 2048
noncomputable def word111 : ℕ := rawNat% "raw/copies/111.bin" 2048

theorem ok108 : pageTest word108 512 = true := by decide +kernel
theorem ok109 : pageTest word109 512 = true := by decide +kernel
theorem ok110 : pageTest word110 512 = true := by decide +kernel
theorem ok111 : pageTest word111 512 = true := by decide +kernel

noncomputable def part27 : Rope := quad word108 word109 word110 word111

theorem part27_law : Law part27 2048 (first word108) (next word111 512) :=
  quad_law ok108 ok109 ok110 ok111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
