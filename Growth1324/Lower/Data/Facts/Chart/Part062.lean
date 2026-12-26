module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1293 to 1308 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1293 : rowsAt 1293 2 = true := by decide +kernel
theorem rows1295 : rowsAt 1295 2 = true := by decide +kernel
theorem rows1297 : rowsAt 1297 2 = true := by decide +kernel
theorem rows1299 : rowsAt 1299 2 = true := by decide +kernel
theorem rows1301 : rowsAt 1301 2 = true := by decide +kernel
theorem rows1303 : rowsAt 1303 2 = true := by decide +kernel
theorem rows1305 : rowsAt 1305 2 = true := by decide +kernel
theorem rows1307 : rowsAt 1307 2 = true := by decide +kernel

theorem part1293 : shared.Region MenuPage.config 1293 1295 0 2498 := region_at (by decide) rows1293 rfl
theorem part1295 : shared.Region MenuPage.config 1295 1297 0 2498 := region_at (by decide) rows1295 rfl
theorem part1297 : shared.Region MenuPage.config 1297 1299 0 2498 := region_at (by decide) rows1297 rfl
theorem part1299 : shared.Region MenuPage.config 1299 1301 0 2498 := region_at (by decide) rows1299 rfl
theorem part1301 : shared.Region MenuPage.config 1301 1303 0 2498 := region_at (by decide) rows1301 rfl
theorem part1303 : shared.Region MenuPage.config 1303 1305 0 2498 := region_at (by decide) rows1303 rfl
theorem part1305 : shared.Region MenuPage.config 1305 1307 0 2498 := region_at (by decide) rows1305 rfl
theorem part1307 : shared.Region MenuPage.config 1307 1309 0 2498 := region_at (by decide) rows1307 rfl

theorem to1297 : shared.Region MenuPage.config 1293 1297 0 2498 := part1293.rows part1295
theorem to1299 : shared.Region MenuPage.config 1293 1299 0 2498 := to1297.rows part1297
theorem to1301 : shared.Region MenuPage.config 1293 1301 0 2498 := to1299.rows part1299
theorem to1303 : shared.Region MenuPage.config 1293 1303 0 2498 := to1301.rows part1301
theorem to1305 : shared.Region MenuPage.config 1293 1305 0 2498 := to1303.rows part1303
theorem to1307 : shared.Region MenuPage.config 1293 1307 0 2498 := to1305.rows part1305

/-- All rows of this module. -/
theorem region1293 : shared.Region MenuPage.config 1293 1309 0 2498 := to1307.rows part1307

end Domino.Motif.TreeChart
