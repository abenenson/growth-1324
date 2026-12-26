module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2445 to 2460 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2445 : rowsAt 2445 2 = true := by decide +kernel
theorem rows2447 : rowsAt 2447 2 = true := by decide +kernel
theorem rows2449 : rowsAt 2449 2 = true := by decide +kernel
theorem rows2451 : rowsAt 2451 2 = true := by decide +kernel
theorem rows2453 : rowsAt 2453 2 = true := by decide +kernel
theorem rows2455 : rowsAt 2455 2 = true := by decide +kernel
theorem rows2457 : rowsAt 2457 2 = true := by decide +kernel
theorem rows2459 : rowsAt 2459 2 = true := by decide +kernel

theorem part2445 : shared.Region MenuPage.config 2445 2447 0 2498 := region_at (by decide) rows2445 rfl
theorem part2447 : shared.Region MenuPage.config 2447 2449 0 2498 := region_at (by decide) rows2447 rfl
theorem part2449 : shared.Region MenuPage.config 2449 2451 0 2498 := region_at (by decide) rows2449 rfl
theorem part2451 : shared.Region MenuPage.config 2451 2453 0 2498 := region_at (by decide) rows2451 rfl
theorem part2453 : shared.Region MenuPage.config 2453 2455 0 2498 := region_at (by decide) rows2453 rfl
theorem part2455 : shared.Region MenuPage.config 2455 2457 0 2498 := region_at (by decide) rows2455 rfl
theorem part2457 : shared.Region MenuPage.config 2457 2459 0 2498 := region_at (by decide) rows2457 rfl
theorem part2459 : shared.Region MenuPage.config 2459 2461 0 2498 := region_at (by decide) rows2459 rfl

theorem to2449 : shared.Region MenuPage.config 2445 2449 0 2498 := part2445.rows part2447
theorem to2451 : shared.Region MenuPage.config 2445 2451 0 2498 := to2449.rows part2449
theorem to2453 : shared.Region MenuPage.config 2445 2453 0 2498 := to2451.rows part2451
theorem to2455 : shared.Region MenuPage.config 2445 2455 0 2498 := to2453.rows part2453
theorem to2457 : shared.Region MenuPage.config 2445 2457 0 2498 := to2455.rows part2455
theorem to2459 : shared.Region MenuPage.config 2445 2459 0 2498 := to2457.rows part2457

/-- All rows of this module. -/
theorem region2445 : shared.Region MenuPage.config 2445 2461 0 2498 := to2459.rows part2459

end Domino.Motif.TreeChart
