module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 150 to 156 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep150_ok : keep150.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep151_ok : keep151.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep152_ok : keep152.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep153_ok : keep153.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep154_ok : keep154.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep155_ok : keep155.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep156_ok : keep156.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
