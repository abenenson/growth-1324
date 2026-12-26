module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 40 to 49 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep040_ok : keep040.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep041_ok : keep041.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep042_ok : keep042.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep043_ok : keep043.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep044_ok : keep044.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep045_ok : keep045.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep046_ok : keep046.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep047_ok : keep047.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep048_ok : keep048.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep049_ok : keep049.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
