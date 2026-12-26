module

public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.PlaceSums

/-! Kept sums at places: pages 8 to 13 of 15, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem place008_ok : walkQ kept Rule.Real.nameAt positive 4000 32000 = true := by decide +kernel
theorem place009_ok : walkQ kept Rule.Real.nameAt positive 4000 36000 = true := by decide +kernel
theorem place010_ok : walkQ kept Rule.Real.nameAt positive 4000 40000 = true := by decide +kernel
theorem place011_ok : walkQ kept Rule.Real.nameAt positive 4000 44000 = true := by decide +kernel
theorem place012_ok : walkQ kept Rule.Real.nameAt positive 4000 48000 = true := by decide +kernel
theorem place013_ok : walkQ kept Rule.Real.nameAt positive 4000 52000 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
