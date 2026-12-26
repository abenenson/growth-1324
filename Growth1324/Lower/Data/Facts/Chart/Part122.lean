module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2253 to 2268 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2253 : rowsAt 2253 2 = true := by decide +kernel
theorem rows2255 : rowsAt 2255 2 = true := by decide +kernel
theorem rows2257 : rowsAt 2257 2 = true := by decide +kernel
theorem rows2259 : rowsAt 2259 2 = true := by decide +kernel
theorem rows2261 : rowsAt 2261 2 = true := by decide +kernel
theorem rows2263 : rowsAt 2263 2 = true := by decide +kernel
theorem rows2265 : rowsAt 2265 2 = true := by decide +kernel
theorem rows2267 : rowsAt 2267 2 = true := by decide +kernel

theorem part2253 : shared.Region MenuPage.config 2253 2255 0 2498 := region_at (by decide) rows2253 rfl
theorem part2255 : shared.Region MenuPage.config 2255 2257 0 2498 := region_at (by decide) rows2255 rfl
theorem part2257 : shared.Region MenuPage.config 2257 2259 0 2498 := region_at (by decide) rows2257 rfl
theorem part2259 : shared.Region MenuPage.config 2259 2261 0 2498 := region_at (by decide) rows2259 rfl
theorem part2261 : shared.Region MenuPage.config 2261 2263 0 2498 := region_at (by decide) rows2261 rfl
theorem part2263 : shared.Region MenuPage.config 2263 2265 0 2498 := region_at (by decide) rows2263 rfl
theorem part2265 : shared.Region MenuPage.config 2265 2267 0 2498 := region_at (by decide) rows2265 rfl
theorem part2267 : shared.Region MenuPage.config 2267 2269 0 2498 := region_at (by decide) rows2267 rfl

theorem to2257 : shared.Region MenuPage.config 2253 2257 0 2498 := part2253.rows part2255
theorem to2259 : shared.Region MenuPage.config 2253 2259 0 2498 := to2257.rows part2257
theorem to2261 : shared.Region MenuPage.config 2253 2261 0 2498 := to2259.rows part2259
theorem to2263 : shared.Region MenuPage.config 2253 2263 0 2498 := to2261.rows part2261
theorem to2265 : shared.Region MenuPage.config 2253 2265 0 2498 := to2263.rows part2263
theorem to2267 : shared.Region MenuPage.config 2253 2267 0 2498 := to2265.rows part2265

/-- All rows of this module. -/
theorem region2253 : shared.Region MenuPage.config 2253 2269 0 2498 := to2267.rows part2267

end Domino.Motif.TreeChart
