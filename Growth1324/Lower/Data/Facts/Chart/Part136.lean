module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2477 to 2492 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2477 : rowsAt 2477 2 = true := by decide +kernel
theorem rows2479 : rowsAt 2479 2 = true := by decide +kernel
theorem rows2481 : rowsAt 2481 2 = true := by decide +kernel
theorem rows2483 : rowsAt 2483 2 = true := by decide +kernel
theorem rows2485 : rowsAt 2485 2 = true := by decide +kernel
theorem rows2487 : rowsAt 2487 2 = true := by decide +kernel
theorem rows2489 : rowsAt 2489 2 = true := by decide +kernel
theorem rows2491 : rowsAt 2491 2 = true := by decide +kernel

theorem part2477 : shared.Region MenuPage.config 2477 2479 0 2498 := region_at (by decide) rows2477 rfl
theorem part2479 : shared.Region MenuPage.config 2479 2481 0 2498 := region_at (by decide) rows2479 rfl
theorem part2481 : shared.Region MenuPage.config 2481 2483 0 2498 := region_at (by decide) rows2481 rfl
theorem part2483 : shared.Region MenuPage.config 2483 2485 0 2498 := region_at (by decide) rows2483 rfl
theorem part2485 : shared.Region MenuPage.config 2485 2487 0 2498 := region_at (by decide) rows2485 rfl
theorem part2487 : shared.Region MenuPage.config 2487 2489 0 2498 := region_at (by decide) rows2487 rfl
theorem part2489 : shared.Region MenuPage.config 2489 2491 0 2498 := region_at (by decide) rows2489 rfl
theorem part2491 : shared.Region MenuPage.config 2491 2493 0 2498 := region_at (by decide) rows2491 rfl

theorem to2481 : shared.Region MenuPage.config 2477 2481 0 2498 := part2477.rows part2479
theorem to2483 : shared.Region MenuPage.config 2477 2483 0 2498 := to2481.rows part2481
theorem to2485 : shared.Region MenuPage.config 2477 2485 0 2498 := to2483.rows part2483
theorem to2487 : shared.Region MenuPage.config 2477 2487 0 2498 := to2485.rows part2485
theorem to2489 : shared.Region MenuPage.config 2477 2489 0 2498 := to2487.rows part2487
theorem to2491 : shared.Region MenuPage.config 2477 2491 0 2498 := to2489.rows part2489

/-- All rows of this module. -/
theorem region2477 : shared.Region MenuPage.config 2477 2493 0 2498 := to2491.rows part2491

end Domino.Motif.TreeChart
