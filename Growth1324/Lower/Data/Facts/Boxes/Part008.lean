module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Boxes: pages 56 to 63 of 79, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem run056_ok : run056.all (rowQ boxes params) = true := by decide +kernel
theorem run057_ok : run057.all (rowQ boxes params) = true := by decide +kernel
theorem run058_ok : run058.all (rowQ boxes params) = true := by decide +kernel
theorem run059_ok : run059.all (rowQ boxes params) = true := by decide +kernel
theorem run060_ok : run060.all (rowQ boxes params) = true := by decide +kernel
theorem run061_ok : run061.all (rowQ boxes params) = true := by decide +kernel
theorem run062_ok : run062.all (rowQ boxes params) = true := by decide +kernel
theorem run063_ok : run063.all (rowQ boxes params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
