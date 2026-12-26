module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1597 to 1612 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1597 : rowsAt 1597 2 = true := by decide +kernel
theorem rows1599 : rowsAt 1599 2 = true := by decide +kernel
theorem rows1601 : rowsAt 1601 2 = true := by decide +kernel
theorem rows1603 : rowsAt 1603 2 = true := by decide +kernel
theorem rows1605 : rowsAt 1605 2 = true := by decide +kernel
theorem rows1607 : rowsAt 1607 2 = true := by decide +kernel
theorem rows1609 : rowsAt 1609 2 = true := by decide +kernel
theorem rows1611 : rowsAt 1611 2 = true := by decide +kernel

theorem part1597 : shared.Region MenuPage.config 1597 1599 0 2498 := region_at (by decide) rows1597 rfl
theorem part1599 : shared.Region MenuPage.config 1599 1601 0 2498 := region_at (by decide) rows1599 rfl
theorem part1601 : shared.Region MenuPage.config 1601 1603 0 2498 := region_at (by decide) rows1601 rfl
theorem part1603 : shared.Region MenuPage.config 1603 1605 0 2498 := region_at (by decide) rows1603 rfl
theorem part1605 : shared.Region MenuPage.config 1605 1607 0 2498 := region_at (by decide) rows1605 rfl
theorem part1607 : shared.Region MenuPage.config 1607 1609 0 2498 := region_at (by decide) rows1607 rfl
theorem part1609 : shared.Region MenuPage.config 1609 1611 0 2498 := region_at (by decide) rows1609 rfl
theorem part1611 : shared.Region MenuPage.config 1611 1613 0 2498 := region_at (by decide) rows1611 rfl

theorem to1601 : shared.Region MenuPage.config 1597 1601 0 2498 := part1597.rows part1599
theorem to1603 : shared.Region MenuPage.config 1597 1603 0 2498 := to1601.rows part1601
theorem to1605 : shared.Region MenuPage.config 1597 1605 0 2498 := to1603.rows part1603
theorem to1607 : shared.Region MenuPage.config 1597 1607 0 2498 := to1605.rows part1605
theorem to1609 : shared.Region MenuPage.config 1597 1609 0 2498 := to1607.rows part1607
theorem to1611 : shared.Region MenuPage.config 1597 1611 0 2498 := to1609.rows part1609

/-- All rows of this module. -/
theorem region1597 : shared.Region MenuPage.config 1597 1613 0 2498 := to1611.rows part1611

end Domino.Motif.TreeChart
