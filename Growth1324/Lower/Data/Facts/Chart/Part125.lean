module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2301 to 2316 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2301 : rowsAt 2301 2 = true := by decide +kernel
theorem rows2303 : rowsAt 2303 2 = true := by decide +kernel
theorem rows2305 : rowsAt 2305 2 = true := by decide +kernel
theorem rows2307 : rowsAt 2307 2 = true := by decide +kernel
theorem rows2309 : rowsAt 2309 2 = true := by decide +kernel
theorem rows2311 : rowsAt 2311 2 = true := by decide +kernel
theorem rows2313 : rowsAt 2313 2 = true := by decide +kernel
theorem rows2315 : rowsAt 2315 2 = true := by decide +kernel

theorem part2301 : shared.Region MenuPage.config 2301 2303 0 2498 := region_at (by decide) rows2301 rfl
theorem part2303 : shared.Region MenuPage.config 2303 2305 0 2498 := region_at (by decide) rows2303 rfl
theorem part2305 : shared.Region MenuPage.config 2305 2307 0 2498 := region_at (by decide) rows2305 rfl
theorem part2307 : shared.Region MenuPage.config 2307 2309 0 2498 := region_at (by decide) rows2307 rfl
theorem part2309 : shared.Region MenuPage.config 2309 2311 0 2498 := region_at (by decide) rows2309 rfl
theorem part2311 : shared.Region MenuPage.config 2311 2313 0 2498 := region_at (by decide) rows2311 rfl
theorem part2313 : shared.Region MenuPage.config 2313 2315 0 2498 := region_at (by decide) rows2313 rfl
theorem part2315 : shared.Region MenuPage.config 2315 2317 0 2498 := region_at (by decide) rows2315 rfl

theorem to2305 : shared.Region MenuPage.config 2301 2305 0 2498 := part2301.rows part2303
theorem to2307 : shared.Region MenuPage.config 2301 2307 0 2498 := to2305.rows part2305
theorem to2309 : shared.Region MenuPage.config 2301 2309 0 2498 := to2307.rows part2307
theorem to2311 : shared.Region MenuPage.config 2301 2311 0 2498 := to2309.rows part2309
theorem to2313 : shared.Region MenuPage.config 2301 2313 0 2498 := to2311.rows part2311
theorem to2315 : shared.Region MenuPage.config 2301 2315 0 2498 := to2313.rows part2313

/-- All rows of this module. -/
theorem region2301 : shared.Region MenuPage.config 2301 2317 0 2498 := to2315.rows part2315

end Domino.Motif.TreeChart
