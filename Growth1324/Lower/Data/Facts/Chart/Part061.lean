module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1277 to 1292 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1277 : rowsAt 1277 2 = true := by decide +kernel
theorem rows1279 : rowsAt 1279 2 = true := by decide +kernel
theorem rows1281 : rowsAt 1281 2 = true := by decide +kernel
theorem rows1283 : rowsAt 1283 2 = true := by decide +kernel
theorem rows1285 : rowsAt 1285 2 = true := by decide +kernel
theorem rows1287 : rowsAt 1287 2 = true := by decide +kernel
theorem rows1289 : rowsAt 1289 2 = true := by decide +kernel
theorem rows1291 : rowsAt 1291 2 = true := by decide +kernel

theorem part1277 : shared.Region MenuPage.config 1277 1279 0 2498 := region_at (by decide) rows1277 rfl
theorem part1279 : shared.Region MenuPage.config 1279 1281 0 2498 := region_at (by decide) rows1279 rfl
theorem part1281 : shared.Region MenuPage.config 1281 1283 0 2498 := region_at (by decide) rows1281 rfl
theorem part1283 : shared.Region MenuPage.config 1283 1285 0 2498 := region_at (by decide) rows1283 rfl
theorem part1285 : shared.Region MenuPage.config 1285 1287 0 2498 := region_at (by decide) rows1285 rfl
theorem part1287 : shared.Region MenuPage.config 1287 1289 0 2498 := region_at (by decide) rows1287 rfl
theorem part1289 : shared.Region MenuPage.config 1289 1291 0 2498 := region_at (by decide) rows1289 rfl
theorem part1291 : shared.Region MenuPage.config 1291 1293 0 2498 := region_at (by decide) rows1291 rfl

theorem to1281 : shared.Region MenuPage.config 1277 1281 0 2498 := part1277.rows part1279
theorem to1283 : shared.Region MenuPage.config 1277 1283 0 2498 := to1281.rows part1281
theorem to1285 : shared.Region MenuPage.config 1277 1285 0 2498 := to1283.rows part1283
theorem to1287 : shared.Region MenuPage.config 1277 1287 0 2498 := to1285.rows part1285
theorem to1289 : shared.Region MenuPage.config 1277 1289 0 2498 := to1287.rows part1287
theorem to1291 : shared.Region MenuPage.config 1277 1291 0 2498 := to1289.rows part1289

/-- All rows of this module. -/
theorem region1277 : shared.Region MenuPage.config 1277 1293 0 2498 := to1291.rows part1291

end Domino.Motif.TreeChart
