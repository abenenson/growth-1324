module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 140 to 149 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep140_ok : keep140.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep141_ok : keep141.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep142_ok : keep142.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep143_ok : keep143.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep144_ok : keep144.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep145_ok : keep145.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep146_ok : keep146.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep147_ok : keep147.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep148_ok : keep148.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep149_ok : keep149.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
