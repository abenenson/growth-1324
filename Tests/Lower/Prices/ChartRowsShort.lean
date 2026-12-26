module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # Rows with short labels, near the start of the chart -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem short2 : rowsAt 2 2 = true := by decide +kernel
theorem short4 : rowsAt 4 3 = true := by decide +kernel
theorem short100 : rowsAt 100 2 = true := by decide +kernel

theorem short_region : shared.Region MenuPage.config 2 7 0 2498 :=
  (region_at (by decide) short2 rfl).rows (region_at (by decide) short4 rfl)

end Domino.Motif.TreeChart
