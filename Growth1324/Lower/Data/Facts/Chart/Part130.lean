module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2381 to 2396 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2381 : rowsAt 2381 2 = true := by decide +kernel
theorem rows2383 : rowsAt 2383 2 = true := by decide +kernel
theorem rows2385 : rowsAt 2385 2 = true := by decide +kernel
theorem rows2387 : rowsAt 2387 2 = true := by decide +kernel
theorem rows2389 : rowsAt 2389 2 = true := by decide +kernel
theorem rows2391 : rowsAt 2391 2 = true := by decide +kernel
theorem rows2393 : rowsAt 2393 2 = true := by decide +kernel
theorem rows2395 : rowsAt 2395 2 = true := by decide +kernel

theorem part2381 : shared.Region MenuPage.config 2381 2383 0 2498 := region_at (by decide) rows2381 rfl
theorem part2383 : shared.Region MenuPage.config 2383 2385 0 2498 := region_at (by decide) rows2383 rfl
theorem part2385 : shared.Region MenuPage.config 2385 2387 0 2498 := region_at (by decide) rows2385 rfl
theorem part2387 : shared.Region MenuPage.config 2387 2389 0 2498 := region_at (by decide) rows2387 rfl
theorem part2389 : shared.Region MenuPage.config 2389 2391 0 2498 := region_at (by decide) rows2389 rfl
theorem part2391 : shared.Region MenuPage.config 2391 2393 0 2498 := region_at (by decide) rows2391 rfl
theorem part2393 : shared.Region MenuPage.config 2393 2395 0 2498 := region_at (by decide) rows2393 rfl
theorem part2395 : shared.Region MenuPage.config 2395 2397 0 2498 := region_at (by decide) rows2395 rfl

theorem to2385 : shared.Region MenuPage.config 2381 2385 0 2498 := part2381.rows part2383
theorem to2387 : shared.Region MenuPage.config 2381 2387 0 2498 := to2385.rows part2385
theorem to2389 : shared.Region MenuPage.config 2381 2389 0 2498 := to2387.rows part2387
theorem to2391 : shared.Region MenuPage.config 2381 2391 0 2498 := to2389.rows part2389
theorem to2393 : shared.Region MenuPage.config 2381 2393 0 2498 := to2391.rows part2391
theorem to2395 : shared.Region MenuPage.config 2381 2395 0 2498 := to2393.rows part2393

/-- All rows of this module. -/
theorem region2381 : shared.Region MenuPage.config 2381 2397 0 2498 := to2395.rows part2395

end Domino.Motif.TreeChart
