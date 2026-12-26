module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1309 to 1324 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1309 : rowsAt 1309 2 = true := by decide +kernel
theorem rows1311 : rowsAt 1311 2 = true := by decide +kernel
theorem rows1313 : rowsAt 1313 2 = true := by decide +kernel
theorem rows1315 : rowsAt 1315 2 = true := by decide +kernel
theorem rows1317 : rowsAt 1317 2 = true := by decide +kernel
theorem rows1319 : rowsAt 1319 2 = true := by decide +kernel
theorem rows1321 : rowsAt 1321 2 = true := by decide +kernel
theorem rows1323 : rowsAt 1323 2 = true := by decide +kernel

theorem part1309 : shared.Region MenuPage.config 1309 1311 0 2498 := region_at (by decide) rows1309 rfl
theorem part1311 : shared.Region MenuPage.config 1311 1313 0 2498 := region_at (by decide) rows1311 rfl
theorem part1313 : shared.Region MenuPage.config 1313 1315 0 2498 := region_at (by decide) rows1313 rfl
theorem part1315 : shared.Region MenuPage.config 1315 1317 0 2498 := region_at (by decide) rows1315 rfl
theorem part1317 : shared.Region MenuPage.config 1317 1319 0 2498 := region_at (by decide) rows1317 rfl
theorem part1319 : shared.Region MenuPage.config 1319 1321 0 2498 := region_at (by decide) rows1319 rfl
theorem part1321 : shared.Region MenuPage.config 1321 1323 0 2498 := region_at (by decide) rows1321 rfl
theorem part1323 : shared.Region MenuPage.config 1323 1325 0 2498 := region_at (by decide) rows1323 rfl

theorem to1313 : shared.Region MenuPage.config 1309 1313 0 2498 := part1309.rows part1311
theorem to1315 : shared.Region MenuPage.config 1309 1315 0 2498 := to1313.rows part1313
theorem to1317 : shared.Region MenuPage.config 1309 1317 0 2498 := to1315.rows part1315
theorem to1319 : shared.Region MenuPage.config 1309 1319 0 2498 := to1317.rows part1317
theorem to1321 : shared.Region MenuPage.config 1309 1321 0 2498 := to1319.rows part1319
theorem to1323 : shared.Region MenuPage.config 1309 1323 0 2498 := to1321.rows part1321

/-- All rows of this module. -/
theorem region1309 : shared.Region MenuPage.config 1309 1325 0 2498 := to1323.rows part1323

end Domino.Motif.TreeChart
