module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2493 to 2508 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2493 : rowsAt 2493 2 = true := by decide +kernel
theorem rows2495 : rowsAt 2495 2 = true := by decide +kernel
theorem rows2497 : rowsAt 2497 2 = true := by decide +kernel
theorem rows2499 : rowsAt 2499 2 = true := by decide +kernel
theorem rows2501 : rowsAt 2501 2 = true := by decide +kernel
theorem rows2503 : rowsAt 2503 2 = true := by decide +kernel
theorem rows2505 : rowsAt 2505 2 = true := by decide +kernel
theorem rows2507 : rowsAt 2507 2 = true := by decide +kernel

theorem part2493 : shared.Region MenuPage.config 2493 2495 0 2498 := region_at (by decide) rows2493 rfl
theorem part2495 : shared.Region MenuPage.config 2495 2497 0 2498 := region_at (by decide) rows2495 rfl
theorem part2497 : shared.Region MenuPage.config 2497 2499 0 2498 := region_at (by decide) rows2497 rfl
theorem part2499 : shared.Region MenuPage.config 2499 2501 0 2498 := region_at (by decide) rows2499 rfl
theorem part2501 : shared.Region MenuPage.config 2501 2503 0 2498 := region_at (by decide) rows2501 rfl
theorem part2503 : shared.Region MenuPage.config 2503 2505 0 2498 := region_at (by decide) rows2503 rfl
theorem part2505 : shared.Region MenuPage.config 2505 2507 0 2498 := region_at (by decide) rows2505 rfl
theorem part2507 : shared.Region MenuPage.config 2507 2509 0 2498 := region_at (by decide) rows2507 rfl

theorem to2497 : shared.Region MenuPage.config 2493 2497 0 2498 := part2493.rows part2495
theorem to2499 : shared.Region MenuPage.config 2493 2499 0 2498 := to2497.rows part2497
theorem to2501 : shared.Region MenuPage.config 2493 2501 0 2498 := to2499.rows part2499
theorem to2503 : shared.Region MenuPage.config 2493 2503 0 2498 := to2501.rows part2501
theorem to2505 : shared.Region MenuPage.config 2493 2505 0 2498 := to2503.rows part2503
theorem to2507 : shared.Region MenuPage.config 2493 2507 0 2498 := to2505.rows part2505

/-- All rows of this module. -/
theorem region2493 : shared.Region MenuPage.config 2493 2509 0 2498 := to2507.rows part2507

end Domino.Motif.TreeChart
