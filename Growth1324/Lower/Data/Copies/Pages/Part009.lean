module

public import Growth1324.Lower.Finite.Copies.Stored.JoinedWords
meta import Growth1324.Shared.TableCommands

/-! # Copies 18432 to 20479

The words are read from checked bytes. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Full

noncomputable def word36 : ℕ := rawNat% "raw/copies/036.bin" 2048
noncomputable def word37 : ℕ := rawNat% "raw/copies/037.bin" 2048
noncomputable def word38 : ℕ := rawNat% "raw/copies/038.bin" 2048
noncomputable def word39 : ℕ := rawNat% "raw/copies/039.bin" 2048

theorem ok36 : pageTest word36 512 = true := by decide +kernel
theorem ok37 : pageTest word37 512 = true := by decide +kernel
theorem ok38 : pageTest word38 512 = true := by decide +kernel
theorem ok39 : pageTest word39 512 = true := by decide +kernel

noncomputable def part9 : Rope := quad word36 word37 word38 word39

theorem part9_law : Law part9 2048 (first word36) (next word39 512) :=
  quad_law ok36 ok37 ok38 ok39 (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Full
