module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1565 to 1580 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1565 : rowsAt 1565 2 = true := by decide +kernel
theorem rows1567 : rowsAt 1567 2 = true := by decide +kernel
theorem rows1569 : rowsAt 1569 2 = true := by decide +kernel
theorem rows1571 : rowsAt 1571 2 = true := by decide +kernel
theorem rows1573 : rowsAt 1573 2 = true := by decide +kernel
theorem rows1575 : rowsAt 1575 2 = true := by decide +kernel
theorem rows1577 : rowsAt 1577 2 = true := by decide +kernel
theorem rows1579 : rowsAt 1579 2 = true := by decide +kernel

theorem part1565 : shared.Region MenuPage.config 1565 1567 0 2498 := region_at (by decide) rows1565 rfl
theorem part1567 : shared.Region MenuPage.config 1567 1569 0 2498 := region_at (by decide) rows1567 rfl
theorem part1569 : shared.Region MenuPage.config 1569 1571 0 2498 := region_at (by decide) rows1569 rfl
theorem part1571 : shared.Region MenuPage.config 1571 1573 0 2498 := region_at (by decide) rows1571 rfl
theorem part1573 : shared.Region MenuPage.config 1573 1575 0 2498 := region_at (by decide) rows1573 rfl
theorem part1575 : shared.Region MenuPage.config 1575 1577 0 2498 := region_at (by decide) rows1575 rfl
theorem part1577 : shared.Region MenuPage.config 1577 1579 0 2498 := region_at (by decide) rows1577 rfl
theorem part1579 : shared.Region MenuPage.config 1579 1581 0 2498 := region_at (by decide) rows1579 rfl

theorem to1569 : shared.Region MenuPage.config 1565 1569 0 2498 := part1565.rows part1567
theorem to1571 : shared.Region MenuPage.config 1565 1571 0 2498 := to1569.rows part1569
theorem to1573 : shared.Region MenuPage.config 1565 1573 0 2498 := to1571.rows part1571
theorem to1575 : shared.Region MenuPage.config 1565 1575 0 2498 := to1573.rows part1573
theorem to1577 : shared.Region MenuPage.config 1565 1577 0 2498 := to1575.rows part1575
theorem to1579 : shared.Region MenuPage.config 1565 1579 0 2498 := to1577.rows part1577

/-- All rows of this module. -/
theorem region1565 : shared.Region MenuPage.config 1565 1581 0 2498 := to1579.rows part1579

end Domino.Motif.TreeChart
