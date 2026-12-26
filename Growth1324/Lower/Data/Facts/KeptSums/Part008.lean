module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 70 to 79 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep070_ok : keep070.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep071_ok : keep071.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep072_ok : keep072.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep073_ok : keep073.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep074_ok : keep074.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep075_ok : keep075.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep076_ok : keep076.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep077_ok : keep077.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep078_ok : keep078.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep079_ok : keep079.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
