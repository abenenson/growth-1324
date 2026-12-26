module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1581 to 1596 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1581 : rowsAt 1581 2 = true := by decide +kernel
theorem rows1583 : rowsAt 1583 2 = true := by decide +kernel
theorem rows1585 : rowsAt 1585 2 = true := by decide +kernel
theorem rows1587 : rowsAt 1587 2 = true := by decide +kernel
theorem rows1589 : rowsAt 1589 2 = true := by decide +kernel
theorem rows1591 : rowsAt 1591 2 = true := by decide +kernel
theorem rows1593 : rowsAt 1593 2 = true := by decide +kernel
theorem rows1595 : rowsAt 1595 2 = true := by decide +kernel

theorem part1581 : shared.Region MenuPage.config 1581 1583 0 2498 := region_at (by decide) rows1581 rfl
theorem part1583 : shared.Region MenuPage.config 1583 1585 0 2498 := region_at (by decide) rows1583 rfl
theorem part1585 : shared.Region MenuPage.config 1585 1587 0 2498 := region_at (by decide) rows1585 rfl
theorem part1587 : shared.Region MenuPage.config 1587 1589 0 2498 := region_at (by decide) rows1587 rfl
theorem part1589 : shared.Region MenuPage.config 1589 1591 0 2498 := region_at (by decide) rows1589 rfl
theorem part1591 : shared.Region MenuPage.config 1591 1593 0 2498 := region_at (by decide) rows1591 rfl
theorem part1593 : shared.Region MenuPage.config 1593 1595 0 2498 := region_at (by decide) rows1593 rfl
theorem part1595 : shared.Region MenuPage.config 1595 1597 0 2498 := region_at (by decide) rows1595 rfl

theorem to1585 : shared.Region MenuPage.config 1581 1585 0 2498 := part1581.rows part1583
theorem to1587 : shared.Region MenuPage.config 1581 1587 0 2498 := to1585.rows part1585
theorem to1589 : shared.Region MenuPage.config 1581 1589 0 2498 := to1587.rows part1587
theorem to1591 : shared.Region MenuPage.config 1581 1591 0 2498 := to1589.rows part1589
theorem to1593 : shared.Region MenuPage.config 1581 1593 0 2498 := to1591.rows part1591
theorem to1595 : shared.Region MenuPage.config 1581 1595 0 2498 := to1593.rows part1593

/-- All rows of this module. -/
theorem region1581 : shared.Region MenuPage.config 1581 1597 0 2498 := to1595.rows part1595

end Domino.Motif.TreeChart
