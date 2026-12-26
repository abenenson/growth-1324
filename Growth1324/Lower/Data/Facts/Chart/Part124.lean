module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2285 to 2300 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2285 : rowsAt 2285 2 = true := by decide +kernel
theorem rows2287 : rowsAt 2287 2 = true := by decide +kernel
theorem rows2289 : rowsAt 2289 2 = true := by decide +kernel
theorem rows2291 : rowsAt 2291 2 = true := by decide +kernel
theorem rows2293 : rowsAt 2293 2 = true := by decide +kernel
theorem rows2295 : rowsAt 2295 2 = true := by decide +kernel
theorem rows2297 : rowsAt 2297 2 = true := by decide +kernel
theorem rows2299 : rowsAt 2299 2 = true := by decide +kernel

theorem part2285 : shared.Region MenuPage.config 2285 2287 0 2498 := region_at (by decide) rows2285 rfl
theorem part2287 : shared.Region MenuPage.config 2287 2289 0 2498 := region_at (by decide) rows2287 rfl
theorem part2289 : shared.Region MenuPage.config 2289 2291 0 2498 := region_at (by decide) rows2289 rfl
theorem part2291 : shared.Region MenuPage.config 2291 2293 0 2498 := region_at (by decide) rows2291 rfl
theorem part2293 : shared.Region MenuPage.config 2293 2295 0 2498 := region_at (by decide) rows2293 rfl
theorem part2295 : shared.Region MenuPage.config 2295 2297 0 2498 := region_at (by decide) rows2295 rfl
theorem part2297 : shared.Region MenuPage.config 2297 2299 0 2498 := region_at (by decide) rows2297 rfl
theorem part2299 : shared.Region MenuPage.config 2299 2301 0 2498 := region_at (by decide) rows2299 rfl

theorem to2289 : shared.Region MenuPage.config 2285 2289 0 2498 := part2285.rows part2287
theorem to2291 : shared.Region MenuPage.config 2285 2291 0 2498 := to2289.rows part2289
theorem to2293 : shared.Region MenuPage.config 2285 2293 0 2498 := to2291.rows part2291
theorem to2295 : shared.Region MenuPage.config 2285 2295 0 2498 := to2293.rows part2293
theorem to2297 : shared.Region MenuPage.config 2285 2297 0 2498 := to2295.rows part2295
theorem to2299 : shared.Region MenuPage.config 2285 2299 0 2498 := to2297.rows part2297

/-- All rows of this module. -/
theorem region2285 : shared.Region MenuPage.config 2285 2301 0 2498 := to2299.rows part2299

end Domino.Motif.TreeChart
