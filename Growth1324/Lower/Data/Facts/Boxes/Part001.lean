module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Boxes: pages 0 to 7 of 79, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem run000_ok : run000.all (rowQ boxes params) = true := by decide +kernel
theorem run001_ok : run001.all (rowQ boxes params) = true := by decide +kernel
theorem run002_ok : run002.all (rowQ boxes params) = true := by decide +kernel
theorem run003_ok : run003.all (rowQ boxes params) = true := by decide +kernel
theorem run004_ok : run004.all (rowQ boxes params) = true := by decide +kernel
theorem run005_ok : run005.all (rowQ boxes params) = true := by decide +kernel
theorem run006_ok : run006.all (rowQ boxes params) = true := by decide +kernel
theorem run007_ok : run007.all (rowQ boxes params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
