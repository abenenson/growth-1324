module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2589 to 2604 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2589 : rowsAt 2589 2 = true := by decide +kernel
theorem rows2591 : rowsAt 2591 2 = true := by decide +kernel
theorem rows2593 : rowsAt 2593 2 = true := by decide +kernel
theorem rows2595 : rowsAt 2595 2 = true := by decide +kernel
theorem rows2597 : rowsAt 2597 2 = true := by decide +kernel
theorem rows2599 : rowsAt 2599 2 = true := by decide +kernel
theorem rows2601 : rowsAt 2601 2 = true := by decide +kernel
theorem rows2603 : rowsAt 2603 2 = true := by decide +kernel

theorem part2589 : shared.Region MenuPage.config 2589 2591 0 2498 := region_at (by decide) rows2589 rfl
theorem part2591 : shared.Region MenuPage.config 2591 2593 0 2498 := region_at (by decide) rows2591 rfl
theorem part2593 : shared.Region MenuPage.config 2593 2595 0 2498 := region_at (by decide) rows2593 rfl
theorem part2595 : shared.Region MenuPage.config 2595 2597 0 2498 := region_at (by decide) rows2595 rfl
theorem part2597 : shared.Region MenuPage.config 2597 2599 0 2498 := region_at (by decide) rows2597 rfl
theorem part2599 : shared.Region MenuPage.config 2599 2601 0 2498 := region_at (by decide) rows2599 rfl
theorem part2601 : shared.Region MenuPage.config 2601 2603 0 2498 := region_at (by decide) rows2601 rfl
theorem part2603 : shared.Region MenuPage.config 2603 2605 0 2498 := region_at (by decide) rows2603 rfl

theorem to2593 : shared.Region MenuPage.config 2589 2593 0 2498 := part2589.rows part2591
theorem to2595 : shared.Region MenuPage.config 2589 2595 0 2498 := to2593.rows part2593
theorem to2597 : shared.Region MenuPage.config 2589 2597 0 2498 := to2595.rows part2595
theorem to2599 : shared.Region MenuPage.config 2589 2599 0 2498 := to2597.rows part2597
theorem to2601 : shared.Region MenuPage.config 2589 2601 0 2498 := to2599.rows part2599
theorem to2603 : shared.Region MenuPage.config 2589 2603 0 2498 := to2601.rows part2601

/-- All rows of this module. -/
theorem region2589 : shared.Region MenuPage.config 2589 2605 0 2498 := to2603.rows part2603

end Domino.Motif.TreeChart
