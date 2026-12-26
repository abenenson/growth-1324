module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2269 to 2284 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2269 : rowsAt 2269 2 = true := by decide +kernel
theorem rows2271 : rowsAt 2271 2 = true := by decide +kernel
theorem rows2273 : rowsAt 2273 2 = true := by decide +kernel
theorem rows2275 : rowsAt 2275 2 = true := by decide +kernel
theorem rows2277 : rowsAt 2277 2 = true := by decide +kernel
theorem rows2279 : rowsAt 2279 2 = true := by decide +kernel
theorem rows2281 : rowsAt 2281 2 = true := by decide +kernel
theorem rows2283 : rowsAt 2283 2 = true := by decide +kernel

theorem part2269 : shared.Region MenuPage.config 2269 2271 0 2498 := region_at (by decide) rows2269 rfl
theorem part2271 : shared.Region MenuPage.config 2271 2273 0 2498 := region_at (by decide) rows2271 rfl
theorem part2273 : shared.Region MenuPage.config 2273 2275 0 2498 := region_at (by decide) rows2273 rfl
theorem part2275 : shared.Region MenuPage.config 2275 2277 0 2498 := region_at (by decide) rows2275 rfl
theorem part2277 : shared.Region MenuPage.config 2277 2279 0 2498 := region_at (by decide) rows2277 rfl
theorem part2279 : shared.Region MenuPage.config 2279 2281 0 2498 := region_at (by decide) rows2279 rfl
theorem part2281 : shared.Region MenuPage.config 2281 2283 0 2498 := region_at (by decide) rows2281 rfl
theorem part2283 : shared.Region MenuPage.config 2283 2285 0 2498 := region_at (by decide) rows2283 rfl

theorem to2273 : shared.Region MenuPage.config 2269 2273 0 2498 := part2269.rows part2271
theorem to2275 : shared.Region MenuPage.config 2269 2275 0 2498 := to2273.rows part2273
theorem to2277 : shared.Region MenuPage.config 2269 2277 0 2498 := to2275.rows part2275
theorem to2279 : shared.Region MenuPage.config 2269 2279 0 2498 := to2277.rows part2277
theorem to2281 : shared.Region MenuPage.config 2269 2281 0 2498 := to2279.rows part2279
theorem to2283 : shared.Region MenuPage.config 2269 2283 0 2498 := to2281.rows part2281

/-- All rows of this module. -/
theorem region2269 : shared.Region MenuPage.config 2269 2285 0 2498 := to2283.rows part2283

end Domino.Motif.TreeChart
