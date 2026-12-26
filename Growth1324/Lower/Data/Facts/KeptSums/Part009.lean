module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 80 to 89 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep080_ok : keep080.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep081_ok : keep081.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep082_ok : keep082.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep083_ok : keep083.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep084_ok : keep084.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep085_ok : keep085.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep086_ok : keep086.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep087_ok : keep087.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep088_ok : keep088.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep089_ok : keep089.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
