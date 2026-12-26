module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1405 to 1420 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1405 : rowsAt 1405 2 = true := by decide +kernel
theorem rows1407 : rowsAt 1407 2 = true := by decide +kernel
theorem rows1409 : rowsAt 1409 2 = true := by decide +kernel
theorem rows1411 : rowsAt 1411 2 = true := by decide +kernel
theorem rows1413 : rowsAt 1413 2 = true := by decide +kernel
theorem rows1415 : rowsAt 1415 2 = true := by decide +kernel
theorem rows1417 : rowsAt 1417 2 = true := by decide +kernel
theorem rows1419 : rowsAt 1419 2 = true := by decide +kernel

theorem part1405 : shared.Region MenuPage.config 1405 1407 0 2498 := region_at (by decide) rows1405 rfl
theorem part1407 : shared.Region MenuPage.config 1407 1409 0 2498 := region_at (by decide) rows1407 rfl
theorem part1409 : shared.Region MenuPage.config 1409 1411 0 2498 := region_at (by decide) rows1409 rfl
theorem part1411 : shared.Region MenuPage.config 1411 1413 0 2498 := region_at (by decide) rows1411 rfl
theorem part1413 : shared.Region MenuPage.config 1413 1415 0 2498 := region_at (by decide) rows1413 rfl
theorem part1415 : shared.Region MenuPage.config 1415 1417 0 2498 := region_at (by decide) rows1415 rfl
theorem part1417 : shared.Region MenuPage.config 1417 1419 0 2498 := region_at (by decide) rows1417 rfl
theorem part1419 : shared.Region MenuPage.config 1419 1421 0 2498 := region_at (by decide) rows1419 rfl

theorem to1409 : shared.Region MenuPage.config 1405 1409 0 2498 := part1405.rows part1407
theorem to1411 : shared.Region MenuPage.config 1405 1411 0 2498 := to1409.rows part1409
theorem to1413 : shared.Region MenuPage.config 1405 1413 0 2498 := to1411.rows part1411
theorem to1415 : shared.Region MenuPage.config 1405 1415 0 2498 := to1413.rows part1413
theorem to1417 : shared.Region MenuPage.config 1405 1417 0 2498 := to1415.rows part1415
theorem to1419 : shared.Region MenuPage.config 1405 1419 0 2498 := to1417.rows part1417

/-- All rows of this module. -/
theorem region1405 : shared.Region MenuPage.config 1405 1421 0 2498 := to1419.rows part1419

end Domino.Motif.TreeChart
