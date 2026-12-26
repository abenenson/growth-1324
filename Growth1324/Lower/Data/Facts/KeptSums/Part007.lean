module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 60 to 69 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep060_ok : keep060.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep061_ok : keep061.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep062_ok : keep062.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep063_ok : keep063.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep064_ok : keep064.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep065_ok : keep065.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep066_ok : keep066.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep067_ok : keep067.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep068_ok : keep068.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep069_ok : keep069.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
