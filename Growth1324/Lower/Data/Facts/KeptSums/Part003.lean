module

public import Growth1324.Lower.Data.Runs.Boxes
public import Growth1324.Lower.Data.Runs.KeptSums
public import Growth1324.Lower.Finite.Runs.RowTest

/-! Kept sums: pages 20 to 29 of 158, each against the complete tables. -/
@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace Domino.Motif.Bind.KeepStore

theorem keep020_ok : keep020.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep021_ok : keep021.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep022_ok : keep022.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep023_ok : keep023.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep024_ok : keep024.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep025_ok : keep025.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep026_ok : keep026.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep027_ok : keep027.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep028_ok : keep028.all (keepQ boxes kept params) = true := by decide +kernel
theorem keep029_ok : keep029.all (keepQ boxes kept params) = true := by decide +kernel

end Domino.Motif.Bind.KeepStore
