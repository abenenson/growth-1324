module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1373 to 1388 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1373 : rowsAt 1373 2 = true := by decide +kernel
theorem rows1375 : rowsAt 1375 2 = true := by decide +kernel
theorem rows1377 : rowsAt 1377 2 = true := by decide +kernel
theorem rows1379 : rowsAt 1379 2 = true := by decide +kernel
theorem rows1381 : rowsAt 1381 2 = true := by decide +kernel
theorem rows1383 : rowsAt 1383 2 = true := by decide +kernel
theorem rows1385 : rowsAt 1385 2 = true := by decide +kernel
theorem rows1387 : rowsAt 1387 2 = true := by decide +kernel

theorem part1373 : shared.Region MenuPage.config 1373 1375 0 2498 := region_at (by decide) rows1373 rfl
theorem part1375 : shared.Region MenuPage.config 1375 1377 0 2498 := region_at (by decide) rows1375 rfl
theorem part1377 : shared.Region MenuPage.config 1377 1379 0 2498 := region_at (by decide) rows1377 rfl
theorem part1379 : shared.Region MenuPage.config 1379 1381 0 2498 := region_at (by decide) rows1379 rfl
theorem part1381 : shared.Region MenuPage.config 1381 1383 0 2498 := region_at (by decide) rows1381 rfl
theorem part1383 : shared.Region MenuPage.config 1383 1385 0 2498 := region_at (by decide) rows1383 rfl
theorem part1385 : shared.Region MenuPage.config 1385 1387 0 2498 := region_at (by decide) rows1385 rfl
theorem part1387 : shared.Region MenuPage.config 1387 1389 0 2498 := region_at (by decide) rows1387 rfl

theorem to1377 : shared.Region MenuPage.config 1373 1377 0 2498 := part1373.rows part1375
theorem to1379 : shared.Region MenuPage.config 1373 1379 0 2498 := to1377.rows part1377
theorem to1381 : shared.Region MenuPage.config 1373 1381 0 2498 := to1379.rows part1379
theorem to1383 : shared.Region MenuPage.config 1373 1383 0 2498 := to1381.rows part1381
theorem to1385 : shared.Region MenuPage.config 1373 1385 0 2498 := to1383.rows part1383
theorem to1387 : shared.Region MenuPage.config 1373 1387 0 2498 := to1385.rows part1385

/-- All rows of this module. -/
theorem region1373 : shared.Region MenuPage.config 1373 1389 0 2498 := to1387.rows part1387

end Domino.Motif.TreeChart
