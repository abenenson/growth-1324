module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1453 to 1468 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1453 : rowsAt 1453 2 = true := by decide +kernel
theorem rows1455 : rowsAt 1455 2 = true := by decide +kernel
theorem rows1457 : rowsAt 1457 2 = true := by decide +kernel
theorem rows1459 : rowsAt 1459 2 = true := by decide +kernel
theorem rows1461 : rowsAt 1461 2 = true := by decide +kernel
theorem rows1463 : rowsAt 1463 2 = true := by decide +kernel
theorem rows1465 : rowsAt 1465 2 = true := by decide +kernel
theorem rows1467 : rowsAt 1467 2 = true := by decide +kernel

theorem part1453 : shared.Region MenuPage.config 1453 1455 0 2498 := region_at (by decide) rows1453 rfl
theorem part1455 : shared.Region MenuPage.config 1455 1457 0 2498 := region_at (by decide) rows1455 rfl
theorem part1457 : shared.Region MenuPage.config 1457 1459 0 2498 := region_at (by decide) rows1457 rfl
theorem part1459 : shared.Region MenuPage.config 1459 1461 0 2498 := region_at (by decide) rows1459 rfl
theorem part1461 : shared.Region MenuPage.config 1461 1463 0 2498 := region_at (by decide) rows1461 rfl
theorem part1463 : shared.Region MenuPage.config 1463 1465 0 2498 := region_at (by decide) rows1463 rfl
theorem part1465 : shared.Region MenuPage.config 1465 1467 0 2498 := region_at (by decide) rows1465 rfl
theorem part1467 : shared.Region MenuPage.config 1467 1469 0 2498 := region_at (by decide) rows1467 rfl

theorem to1457 : shared.Region MenuPage.config 1453 1457 0 2498 := part1453.rows part1455
theorem to1459 : shared.Region MenuPage.config 1453 1459 0 2498 := to1457.rows part1457
theorem to1461 : shared.Region MenuPage.config 1453 1461 0 2498 := to1459.rows part1459
theorem to1463 : shared.Region MenuPage.config 1453 1463 0 2498 := to1461.rows part1461
theorem to1465 : shared.Region MenuPage.config 1453 1465 0 2498 := to1463.rows part1463
theorem to1467 : shared.Region MenuPage.config 1453 1467 0 2498 := to1465.rows part1465

/-- All rows of this module. -/
theorem region1453 : shared.Region MenuPage.config 1453 1469 0 2498 := to1467.rows part1467

end Domino.Motif.TreeChart
