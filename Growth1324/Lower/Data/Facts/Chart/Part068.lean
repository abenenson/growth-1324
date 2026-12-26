module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1389 to 1404 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1389 : rowsAt 1389 2 = true := by decide +kernel
theorem rows1391 : rowsAt 1391 2 = true := by decide +kernel
theorem rows1393 : rowsAt 1393 2 = true := by decide +kernel
theorem rows1395 : rowsAt 1395 2 = true := by decide +kernel
theorem rows1397 : rowsAt 1397 2 = true := by decide +kernel
theorem rows1399 : rowsAt 1399 2 = true := by decide +kernel
theorem rows1401 : rowsAt 1401 2 = true := by decide +kernel
theorem rows1403 : rowsAt 1403 2 = true := by decide +kernel

theorem part1389 : shared.Region MenuPage.config 1389 1391 0 2498 := region_at (by decide) rows1389 rfl
theorem part1391 : shared.Region MenuPage.config 1391 1393 0 2498 := region_at (by decide) rows1391 rfl
theorem part1393 : shared.Region MenuPage.config 1393 1395 0 2498 := region_at (by decide) rows1393 rfl
theorem part1395 : shared.Region MenuPage.config 1395 1397 0 2498 := region_at (by decide) rows1395 rfl
theorem part1397 : shared.Region MenuPage.config 1397 1399 0 2498 := region_at (by decide) rows1397 rfl
theorem part1399 : shared.Region MenuPage.config 1399 1401 0 2498 := region_at (by decide) rows1399 rfl
theorem part1401 : shared.Region MenuPage.config 1401 1403 0 2498 := region_at (by decide) rows1401 rfl
theorem part1403 : shared.Region MenuPage.config 1403 1405 0 2498 := region_at (by decide) rows1403 rfl

theorem to1393 : shared.Region MenuPage.config 1389 1393 0 2498 := part1389.rows part1391
theorem to1395 : shared.Region MenuPage.config 1389 1395 0 2498 := to1393.rows part1393
theorem to1397 : shared.Region MenuPage.config 1389 1397 0 2498 := to1395.rows part1395
theorem to1399 : shared.Region MenuPage.config 1389 1399 0 2498 := to1397.rows part1397
theorem to1401 : shared.Region MenuPage.config 1389 1401 0 2498 := to1399.rows part1399
theorem to1403 : shared.Region MenuPage.config 1389 1403 0 2498 := to1401.rows part1401

/-- All rows of this module. -/
theorem region1389 : shared.Region MenuPage.config 1389 1405 0 2498 := to1403.rows part1403

end Domino.Motif.TreeChart
