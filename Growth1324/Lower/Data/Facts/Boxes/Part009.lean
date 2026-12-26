module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Boxes: pages 64 to 71 of 79, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem run064_ok : run064.all (rowQ boxes params) = true := by decide +kernel
theorem run065_ok : run065.all (rowQ boxes params) = true := by decide +kernel
theorem run066_ok : run066.all (rowQ boxes params) = true := by decide +kernel
theorem run067_ok : run067.all (rowQ boxes params) = true := by decide +kernel
theorem run068_ok : run068.all (rowQ boxes params) = true := by decide +kernel
theorem run069_ok : run069.all (rowQ boxes params) = true := by decide +kernel
theorem run070_ok : run070.all (rowQ boxes params) = true := by decide +kernel
theorem run071_ok : run071.all (rowQ boxes params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
