module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1325 to 1340 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1325 : rowsAt 1325 2 = true := by decide +kernel
theorem rows1327 : rowsAt 1327 2 = true := by decide +kernel
theorem rows1329 : rowsAt 1329 2 = true := by decide +kernel
theorem rows1331 : rowsAt 1331 2 = true := by decide +kernel
theorem rows1333 : rowsAt 1333 2 = true := by decide +kernel
theorem rows1335 : rowsAt 1335 2 = true := by decide +kernel
theorem rows1337 : rowsAt 1337 2 = true := by decide +kernel
theorem rows1339 : rowsAt 1339 2 = true := by decide +kernel

theorem part1325 : shared.Region MenuPage.config 1325 1327 0 2498 := region_at (by decide) rows1325 rfl
theorem part1327 : shared.Region MenuPage.config 1327 1329 0 2498 := region_at (by decide) rows1327 rfl
theorem part1329 : shared.Region MenuPage.config 1329 1331 0 2498 := region_at (by decide) rows1329 rfl
theorem part1331 : shared.Region MenuPage.config 1331 1333 0 2498 := region_at (by decide) rows1331 rfl
theorem part1333 : shared.Region MenuPage.config 1333 1335 0 2498 := region_at (by decide) rows1333 rfl
theorem part1335 : shared.Region MenuPage.config 1335 1337 0 2498 := region_at (by decide) rows1335 rfl
theorem part1337 : shared.Region MenuPage.config 1337 1339 0 2498 := region_at (by decide) rows1337 rfl
theorem part1339 : shared.Region MenuPage.config 1339 1341 0 2498 := region_at (by decide) rows1339 rfl

theorem to1329 : shared.Region MenuPage.config 1325 1329 0 2498 := part1325.rows part1327
theorem to1331 : shared.Region MenuPage.config 1325 1331 0 2498 := to1329.rows part1329
theorem to1333 : shared.Region MenuPage.config 1325 1333 0 2498 := to1331.rows part1331
theorem to1335 : shared.Region MenuPage.config 1325 1335 0 2498 := to1333.rows part1333
theorem to1337 : shared.Region MenuPage.config 1325 1337 0 2498 := to1335.rows part1335
theorem to1339 : shared.Region MenuPage.config 1325 1339 0 2498 := to1337.rows part1337

/-- All rows of this module. -/
theorem region1325 : shared.Region MenuPage.config 1325 1341 0 2498 := to1339.rows part1339

end Domino.Motif.TreeChart
