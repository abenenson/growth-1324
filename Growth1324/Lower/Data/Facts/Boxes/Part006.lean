module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Boxes: pages 40 to 47 of 79, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem run040_ok : run040.all (rowQ boxes params) = true := by decide +kernel
theorem run041_ok : run041.all (rowQ boxes params) = true := by decide +kernel
theorem run042_ok : run042.all (rowQ boxes params) = true := by decide +kernel
theorem run043_ok : run043.all (rowQ boxes params) = true := by decide +kernel
theorem run044_ok : run044.all (rowQ boxes params) = true := by decide +kernel
theorem run045_ok : run045.all (rowQ boxes params) = true := by decide +kernel
theorem run046_ok : run046.all (rowQ boxes params) = true := by decide +kernel
theorem run047_ok : run047.all (rowQ boxes params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
