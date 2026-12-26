module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Boxes: pages 8 to 15 of 79, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem run008_ok : run008.all (rowQ boxes params) = true := by decide +kernel
theorem run009_ok : run009.all (rowQ boxes params) = true := by decide +kernel
theorem run010_ok : run010.all (rowQ boxes params) = true := by decide +kernel
theorem run011_ok : run011.all (rowQ boxes params) = true := by decide +kernel
theorem run012_ok : run012.all (rowQ boxes params) = true := by decide +kernel
theorem run013_ok : run013.all (rowQ boxes params) = true := by decide +kernel
theorem run014_ok : run014.all (rowQ boxes params) = true := by decide +kernel
theorem run015_ok : run015.all (rowQ boxes params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
