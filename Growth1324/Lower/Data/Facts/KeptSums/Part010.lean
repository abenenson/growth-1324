module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 90 to 99 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep090_ok : keep090.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep091_ok : keep091.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep092_ok : keep092.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep093_ok : keep093.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep094_ok : keep094.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep095_ok : keep095.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep096_ok : keep096.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep097_ok : keep097.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep098_ok : keep098.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep099_ok : keep099.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
