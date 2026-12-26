module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Boxes: pages 24 to 31 of 79, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem run024_ok : run024.all (rowQ boxes params) = true := by decide +kernel
theorem run025_ok : run025.all (rowQ boxes params) = true := by decide +kernel
theorem run026_ok : run026.all (rowQ boxes params) = true := by decide +kernel
theorem run027_ok : run027.all (rowQ boxes params) = true := by decide +kernel
theorem run028_ok : run028.all (rowQ boxes params) = true := by decide +kernel
theorem run029_ok : run029.all (rowQ boxes params) = true := by decide +kernel
theorem run030_ok : run030.all (rowQ boxes params) = true := by decide +kernel
theorem run031_ok : run031.all (rowQ boxes params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
