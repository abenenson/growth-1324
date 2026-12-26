module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1261 to 1276 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1261 : rowsAt 1261 2 = true := by decide +kernel
theorem rows1263 : rowsAt 1263 2 = true := by decide +kernel
theorem rows1265 : rowsAt 1265 2 = true := by decide +kernel
theorem rows1267 : rowsAt 1267 2 = true := by decide +kernel
theorem rows1269 : rowsAt 1269 2 = true := by decide +kernel
theorem rows1271 : rowsAt 1271 2 = true := by decide +kernel
theorem rows1273 : rowsAt 1273 2 = true := by decide +kernel
theorem rows1275 : rowsAt 1275 2 = true := by decide +kernel

theorem part1261 : shared.Region MenuPage.config 1261 1263 0 2498 := region_at (by decide) rows1261 rfl
theorem part1263 : shared.Region MenuPage.config 1263 1265 0 2498 := region_at (by decide) rows1263 rfl
theorem part1265 : shared.Region MenuPage.config 1265 1267 0 2498 := region_at (by decide) rows1265 rfl
theorem part1267 : shared.Region MenuPage.config 1267 1269 0 2498 := region_at (by decide) rows1267 rfl
theorem part1269 : shared.Region MenuPage.config 1269 1271 0 2498 := region_at (by decide) rows1269 rfl
theorem part1271 : shared.Region MenuPage.config 1271 1273 0 2498 := region_at (by decide) rows1271 rfl
theorem part1273 : shared.Region MenuPage.config 1273 1275 0 2498 := region_at (by decide) rows1273 rfl
theorem part1275 : shared.Region MenuPage.config 1275 1277 0 2498 := region_at (by decide) rows1275 rfl

theorem to1265 : shared.Region MenuPage.config 1261 1265 0 2498 := part1261.rows part1263
theorem to1267 : shared.Region MenuPage.config 1261 1267 0 2498 := to1265.rows part1265
theorem to1269 : shared.Region MenuPage.config 1261 1269 0 2498 := to1267.rows part1267
theorem to1271 : shared.Region MenuPage.config 1261 1271 0 2498 := to1269.rows part1269
theorem to1273 : shared.Region MenuPage.config 1261 1273 0 2498 := to1271.rows part1271
theorem to1275 : shared.Region MenuPage.config 1261 1275 0 2498 := to1273.rows part1273

/-- All rows of this module. -/
theorem region1261 : shared.Region MenuPage.config 1261 1277 0 2498 := to1275.rows part1275

end Domino.Motif.TreeChart
