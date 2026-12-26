module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1341 to 1356 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1341 : rowsAt 1341 2 = true := by decide +kernel
theorem rows1343 : rowsAt 1343 2 = true := by decide +kernel
theorem rows1345 : rowsAt 1345 2 = true := by decide +kernel
theorem rows1347 : rowsAt 1347 2 = true := by decide +kernel
theorem rows1349 : rowsAt 1349 2 = true := by decide +kernel
theorem rows1351 : rowsAt 1351 2 = true := by decide +kernel
theorem rows1353 : rowsAt 1353 2 = true := by decide +kernel
theorem rows1355 : rowsAt 1355 2 = true := by decide +kernel

theorem part1341 : shared.Region MenuPage.config 1341 1343 0 2498 := region_at (by decide) rows1341 rfl
theorem part1343 : shared.Region MenuPage.config 1343 1345 0 2498 := region_at (by decide) rows1343 rfl
theorem part1345 : shared.Region MenuPage.config 1345 1347 0 2498 := region_at (by decide) rows1345 rfl
theorem part1347 : shared.Region MenuPage.config 1347 1349 0 2498 := region_at (by decide) rows1347 rfl
theorem part1349 : shared.Region MenuPage.config 1349 1351 0 2498 := region_at (by decide) rows1349 rfl
theorem part1351 : shared.Region MenuPage.config 1351 1353 0 2498 := region_at (by decide) rows1351 rfl
theorem part1353 : shared.Region MenuPage.config 1353 1355 0 2498 := region_at (by decide) rows1353 rfl
theorem part1355 : shared.Region MenuPage.config 1355 1357 0 2498 := region_at (by decide) rows1355 rfl

theorem to1345 : shared.Region MenuPage.config 1341 1345 0 2498 := part1341.rows part1343
theorem to1347 : shared.Region MenuPage.config 1341 1347 0 2498 := to1345.rows part1345
theorem to1349 : shared.Region MenuPage.config 1341 1349 0 2498 := to1347.rows part1347
theorem to1351 : shared.Region MenuPage.config 1341 1351 0 2498 := to1349.rows part1349
theorem to1353 : shared.Region MenuPage.config 1341 1353 0 2498 := to1351.rows part1351
theorem to1355 : shared.Region MenuPage.config 1341 1355 0 2498 := to1353.rows part1353

/-- All rows of this module. -/
theorem region1341 : shared.Region MenuPage.config 1341 1357 0 2498 := to1355.rows part1355

end Domino.Motif.TreeChart
