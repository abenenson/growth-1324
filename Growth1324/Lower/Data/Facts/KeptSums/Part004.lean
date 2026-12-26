module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 30 to 39 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep030_ok : keep030.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep031_ok : keep031.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep032_ok : keep032.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep033_ok : keep033.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep034_ok : keep034.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep035_ok : keep035.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep036_ok : keep036.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep037_ok : keep037.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep038_ok : keep038.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep039_ok : keep039.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
