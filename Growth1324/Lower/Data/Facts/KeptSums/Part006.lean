module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 50 to 59 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep050_ok : keep050.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep051_ok : keep051.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep052_ok : keep052.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep053_ok : keep053.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep054_ok : keep054.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep055_ok : keep055.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep056_ok : keep056.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep057_ok : keep057.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep058_ok : keep058.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep059_ok : keep059.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
