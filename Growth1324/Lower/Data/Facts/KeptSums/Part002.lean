module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 10 to 19 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep010_ok : keep010.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep011_ok : keep011.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep012_ok : keep012.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep013_ok : keep013.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep014_ok : keep014.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep015_ok : keep015.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep016_ok : keep016.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep017_ok : keep017.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep018_ok : keep018.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep019_ok : keep019.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
