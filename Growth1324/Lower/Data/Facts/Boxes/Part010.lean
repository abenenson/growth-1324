module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Boxes: pages 72 to 77 of 79, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem run072_ok : run072.all (rowQ boxes params) = true := by decide +kernel
theorem run073_ok : run073.all (rowQ boxes params) = true := by decide +kernel
theorem run074_ok : run074.all (rowQ boxes params) = true := by decide +kernel
theorem run075_ok : run075.all (rowQ boxes params) = true := by decide +kernel
theorem run076_ok : run076.all (rowQ boxes params) = true := by decide +kernel
theorem run077_ok : run077.all (rowQ boxes params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
