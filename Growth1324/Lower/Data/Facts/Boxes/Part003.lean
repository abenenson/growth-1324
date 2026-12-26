module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Boxes: pages 16 to 23 of 79, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem run016_ok : run016.all (rowQ boxes params) = true := by decide +kernel
theorem run017_ok : run017.all (rowQ boxes params) = true := by decide +kernel
theorem run018_ok : run018.all (rowQ boxes params) = true := by decide +kernel
theorem run019_ok : run019.all (rowQ boxes params) = true := by decide +kernel
theorem run020_ok : run020.all (rowQ boxes params) = true := by decide +kernel
theorem run021_ok : run021.all (rowQ boxes params) = true := by decide +kernel
theorem run022_ok : run022.all (rowQ boxes params) = true := by decide +kernel
theorem run023_ok : run023.all (rowQ boxes params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
