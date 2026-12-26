module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2397 to 2412 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2397 : rowsAt 2397 2 = true := by decide +kernel
theorem rows2399 : rowsAt 2399 2 = true := by decide +kernel
theorem rows2401 : rowsAt 2401 2 = true := by decide +kernel
theorem rows2403 : rowsAt 2403 2 = true := by decide +kernel
theorem rows2405 : rowsAt 2405 2 = true := by decide +kernel
theorem rows2407 : rowsAt 2407 2 = true := by decide +kernel
theorem rows2409 : rowsAt 2409 2 = true := by decide +kernel
theorem rows2411 : rowsAt 2411 2 = true := by decide +kernel

theorem part2397 : shared.Region MenuPage.config 2397 2399 0 2498 := region_at (by decide) rows2397 rfl
theorem part2399 : shared.Region MenuPage.config 2399 2401 0 2498 := region_at (by decide) rows2399 rfl
theorem part2401 : shared.Region MenuPage.config 2401 2403 0 2498 := region_at (by decide) rows2401 rfl
theorem part2403 : shared.Region MenuPage.config 2403 2405 0 2498 := region_at (by decide) rows2403 rfl
theorem part2405 : shared.Region MenuPage.config 2405 2407 0 2498 := region_at (by decide) rows2405 rfl
theorem part2407 : shared.Region MenuPage.config 2407 2409 0 2498 := region_at (by decide) rows2407 rfl
theorem part2409 : shared.Region MenuPage.config 2409 2411 0 2498 := region_at (by decide) rows2409 rfl
theorem part2411 : shared.Region MenuPage.config 2411 2413 0 2498 := region_at (by decide) rows2411 rfl

theorem to2401 : shared.Region MenuPage.config 2397 2401 0 2498 := part2397.rows part2399
theorem to2403 : shared.Region MenuPage.config 2397 2403 0 2498 := to2401.rows part2401
theorem to2405 : shared.Region MenuPage.config 2397 2405 0 2498 := to2403.rows part2403
theorem to2407 : shared.Region MenuPage.config 2397 2407 0 2498 := to2405.rows part2405
theorem to2409 : shared.Region MenuPage.config 2397 2409 0 2498 := to2407.rows part2407
theorem to2411 : shared.Region MenuPage.config 2397 2411 0 2498 := to2409.rows part2409

/-- All rows of this module. -/
theorem region2397 : shared.Region MenuPage.config 2397 2413 0 2498 := to2411.rows part2411

end Domino.Motif.TreeChart
