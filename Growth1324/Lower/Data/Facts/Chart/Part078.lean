module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1549 to 1564 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1549 : rowsAt 1549 2 = true := by decide +kernel
theorem rows1551 : rowsAt 1551 2 = true := by decide +kernel
theorem rows1553 : rowsAt 1553 2 = true := by decide +kernel
theorem rows1555 : rowsAt 1555 2 = true := by decide +kernel
theorem rows1557 : rowsAt 1557 2 = true := by decide +kernel
theorem rows1559 : rowsAt 1559 2 = true := by decide +kernel
theorem rows1561 : rowsAt 1561 2 = true := by decide +kernel
theorem rows1563 : rowsAt 1563 2 = true := by decide +kernel

theorem part1549 : shared.Region MenuPage.config 1549 1551 0 2498 := region_at (by decide) rows1549 rfl
theorem part1551 : shared.Region MenuPage.config 1551 1553 0 2498 := region_at (by decide) rows1551 rfl
theorem part1553 : shared.Region MenuPage.config 1553 1555 0 2498 := region_at (by decide) rows1553 rfl
theorem part1555 : shared.Region MenuPage.config 1555 1557 0 2498 := region_at (by decide) rows1555 rfl
theorem part1557 : shared.Region MenuPage.config 1557 1559 0 2498 := region_at (by decide) rows1557 rfl
theorem part1559 : shared.Region MenuPage.config 1559 1561 0 2498 := region_at (by decide) rows1559 rfl
theorem part1561 : shared.Region MenuPage.config 1561 1563 0 2498 := region_at (by decide) rows1561 rfl
theorem part1563 : shared.Region MenuPage.config 1563 1565 0 2498 := region_at (by decide) rows1563 rfl

theorem to1553 : shared.Region MenuPage.config 1549 1553 0 2498 := part1549.rows part1551
theorem to1555 : shared.Region MenuPage.config 1549 1555 0 2498 := to1553.rows part1553
theorem to1557 : shared.Region MenuPage.config 1549 1557 0 2498 := to1555.rows part1555
theorem to1559 : shared.Region MenuPage.config 1549 1559 0 2498 := to1557.rows part1557
theorem to1561 : shared.Region MenuPage.config 1549 1561 0 2498 := to1559.rows part1559
theorem to1563 : shared.Region MenuPage.config 1549 1563 0 2498 := to1561.rows part1561

/-- All rows of this module. -/
theorem region1549 : shared.Region MenuPage.config 1549 1565 0 2498 := to1563.rows part1563

end Domino.Motif.TreeChart
