module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 100 to 109 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep100_ok : keep100.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep101_ok : keep101.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep102_ok : keep102.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep103_ok : keep103.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep104_ok : keep104.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep105_ok : keep105.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep106_ok : keep106.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep107_ok : keep107.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep108_ok : keep108.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep109_ok : keep109.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
