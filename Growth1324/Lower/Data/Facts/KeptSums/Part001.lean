module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 0 to 9 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep000_ok : keep000.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep001_ok : keep001.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep002_ok : keep002.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep003_ok : keep003.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep004_ok : keep004.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep005_ok : keep005.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep006_ok : keep006.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep007_ok : keep007.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep008_ok : keep008.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep009_ok : keep009.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
