module

public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.PlaceSums

/-! Kept sums at places: pages 0 to 7 of 15, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem place000_ok : walkQ kept Rule.Real.nameAt positive 4000 0 = true := by decide +kernel
theorem place001_ok : walkQ kept Rule.Real.nameAt positive 4000 4000 = true := by decide +kernel
theorem place002_ok : walkQ kept Rule.Real.nameAt positive 4000 8000 = true := by decide +kernel
theorem place003_ok : walkQ kept Rule.Real.nameAt positive 4000 12000 = true := by decide +kernel
theorem place004_ok : walkQ kept Rule.Real.nameAt positive 4000 16000 = true := by decide +kernel
theorem place005_ok : walkQ kept Rule.Real.nameAt positive 4000 20000 = true := by decide +kernel
theorem place006_ok : walkQ kept Rule.Real.nameAt positive 4000 24000 = true := by decide +kernel
theorem place007_ok : walkQ kept Rule.Real.nameAt positive 4000 28000 = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
