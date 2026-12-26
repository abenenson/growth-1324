module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 120 to 129 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep120_ok : keep120.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep121_ok : keep121.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep122_ok : keep122.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep123_ok : keep123.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep124_ok : keep124.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep125_ok : keep125.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep126_ok : keep126.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep127_ok : keep127.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep128_ok : keep128.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep129_ok : keep129.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
