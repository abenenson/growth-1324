module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1469 to 1484 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1469 : rowsAt 1469 2 = true := by decide +kernel
theorem rows1471 : rowsAt 1471 2 = true := by decide +kernel
theorem rows1473 : rowsAt 1473 2 = true := by decide +kernel
theorem rows1475 : rowsAt 1475 2 = true := by decide +kernel
theorem rows1477 : rowsAt 1477 2 = true := by decide +kernel
theorem rows1479 : rowsAt 1479 2 = true := by decide +kernel
theorem rows1481 : rowsAt 1481 2 = true := by decide +kernel
theorem rows1483 : rowsAt 1483 2 = true := by decide +kernel

theorem part1469 : shared.Region MenuPage.config 1469 1471 0 2498 := region_at (by decide) rows1469 rfl
theorem part1471 : shared.Region MenuPage.config 1471 1473 0 2498 := region_at (by decide) rows1471 rfl
theorem part1473 : shared.Region MenuPage.config 1473 1475 0 2498 := region_at (by decide) rows1473 rfl
theorem part1475 : shared.Region MenuPage.config 1475 1477 0 2498 := region_at (by decide) rows1475 rfl
theorem part1477 : shared.Region MenuPage.config 1477 1479 0 2498 := region_at (by decide) rows1477 rfl
theorem part1479 : shared.Region MenuPage.config 1479 1481 0 2498 := region_at (by decide) rows1479 rfl
theorem part1481 : shared.Region MenuPage.config 1481 1483 0 2498 := region_at (by decide) rows1481 rfl
theorem part1483 : shared.Region MenuPage.config 1483 1485 0 2498 := region_at (by decide) rows1483 rfl

theorem to1473 : shared.Region MenuPage.config 1469 1473 0 2498 := part1469.rows part1471
theorem to1475 : shared.Region MenuPage.config 1469 1475 0 2498 := to1473.rows part1473
theorem to1477 : shared.Region MenuPage.config 1469 1477 0 2498 := to1475.rows part1475
theorem to1479 : shared.Region MenuPage.config 1469 1479 0 2498 := to1477.rows part1477
theorem to1481 : shared.Region MenuPage.config 1469 1481 0 2498 := to1479.rows part1479
theorem to1483 : shared.Region MenuPage.config 1469 1483 0 2498 := to1481.rows part1481

/-- All rows of this module. -/
theorem region1469 : shared.Region MenuPage.config 1469 1485 0 2498 := to1483.rows part1483

end Domino.Motif.TreeChart
