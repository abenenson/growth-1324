module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Boxes: pages 48 to 55 of 79, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem run048_ok : run048.all (rowQ boxes params) = true := by decide +kernel
theorem run049_ok : run049.all (rowQ boxes params) = true := by decide +kernel
theorem run050_ok : run050.all (rowQ boxes params) = true := by decide +kernel
theorem run051_ok : run051.all (rowQ boxes params) = true := by decide +kernel
theorem run052_ok : run052.all (rowQ boxes params) = true := by decide +kernel
theorem run053_ok : run053.all (rowQ boxes params) = true := by decide +kernel
theorem run054_ok : run054.all (rowQ boxes params) = true := by decide +kernel
theorem run055_ok : run055.all (rowQ boxes params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
