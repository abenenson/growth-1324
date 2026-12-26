module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # Rows of length 9 and 11 in the middle of the chart -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem middle1601 : rowsAt 1601 1 = true := by decide +kernel
theorem middle1602 : rowsAt 1602 2 = true := by decide +kernel
theorem middle1604 : rowsAt 1604 3 = true := by decide +kernel
theorem middle3000 : rowsAt 3000 2 = true := by decide +kernel

theorem middle_region : shared.Region MenuPage.config 1601 1607 0 2498 :=
  ((region_at (by decide) middle1601 rfl).rows (region_at (by decide) middle1602 rfl)).rows
    (region_at (by decide) middle1604 rfl)

end Domino.Motif.TreeChart
