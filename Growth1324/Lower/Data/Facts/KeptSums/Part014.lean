module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 130 to 139 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep130_ok : keep130.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep131_ok : keep131.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep132_ok : keep132.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep133_ok : keep133.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep134_ok : keep134.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep135_ok : keep135.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep136_ok : keep136.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep137_ok : keep137.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep138_ok : keep138.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep139_ok : keep139.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
