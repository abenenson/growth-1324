module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2237 to 2252 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2237 : rowsAt 2237 2 = true := by decide +kernel
theorem rows2239 : rowsAt 2239 2 = true := by decide +kernel
theorem rows2241 : rowsAt 2241 2 = true := by decide +kernel
theorem rows2243 : rowsAt 2243 2 = true := by decide +kernel
theorem rows2245 : rowsAt 2245 2 = true := by decide +kernel
theorem rows2247 : rowsAt 2247 2 = true := by decide +kernel
theorem rows2249 : rowsAt 2249 2 = true := by decide +kernel
theorem rows2251 : rowsAt 2251 2 = true := by decide +kernel

theorem part2237 : shared.Region MenuPage.config 2237 2239 0 2498 := region_at (by decide) rows2237 rfl
theorem part2239 : shared.Region MenuPage.config 2239 2241 0 2498 := region_at (by decide) rows2239 rfl
theorem part2241 : shared.Region MenuPage.config 2241 2243 0 2498 := region_at (by decide) rows2241 rfl
theorem part2243 : shared.Region MenuPage.config 2243 2245 0 2498 := region_at (by decide) rows2243 rfl
theorem part2245 : shared.Region MenuPage.config 2245 2247 0 2498 := region_at (by decide) rows2245 rfl
theorem part2247 : shared.Region MenuPage.config 2247 2249 0 2498 := region_at (by decide) rows2247 rfl
theorem part2249 : shared.Region MenuPage.config 2249 2251 0 2498 := region_at (by decide) rows2249 rfl
theorem part2251 : shared.Region MenuPage.config 2251 2253 0 2498 := region_at (by decide) rows2251 rfl

theorem to2241 : shared.Region MenuPage.config 2237 2241 0 2498 := part2237.rows part2239
theorem to2243 : shared.Region MenuPage.config 2237 2243 0 2498 := to2241.rows part2241
theorem to2245 : shared.Region MenuPage.config 2237 2245 0 2498 := to2243.rows part2243
theorem to2247 : shared.Region MenuPage.config 2237 2247 0 2498 := to2245.rows part2245
theorem to2249 : shared.Region MenuPage.config 2237 2249 0 2498 := to2247.rows part2247
theorem to2251 : shared.Region MenuPage.config 2237 2251 0 2498 := to2249.rows part2249

/-- All rows of this module. -/
theorem region2237 : shared.Region MenuPage.config 2237 2253 0 2498 := to2251.rows part2251

end Domino.Motif.TreeChart
