module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 110 to 119 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep110_ok : keep110.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep111_ok : keep111.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep112_ok : keep112.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep113_ok : keep113.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep114_ok : keep114.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep115_ok : keep115.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep116_ok : keep116.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep117_ok : keep117.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep118_ok : keep118.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep119_ok : keep119.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
