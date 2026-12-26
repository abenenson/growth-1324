module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Boxes: pages 32 to 39 of 79, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem run032_ok : run032.all (rowQ boxes params) = true := by decide +kernel
theorem run033_ok : run033.all (rowQ boxes params) = true := by decide +kernel
theorem run034_ok : run034.all (rowQ boxes params) = true := by decide +kernel
theorem run035_ok : run035.all (rowQ boxes params) = true := by decide +kernel
theorem run036_ok : run036.all (rowQ boxes params) = true := by decide +kernel
theorem run037_ok : run037.all (rowQ boxes params) = true := by decide +kernel
theorem run038_ok : run038.all (rowQ boxes params) = true := by decide +kernel
theorem run039_ok : run039.all (rowQ boxes params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
