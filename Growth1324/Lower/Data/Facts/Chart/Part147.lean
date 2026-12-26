module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2653 to 2668 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2653 : rowsAt 2653 2 = true := by decide +kernel
theorem rows2655 : rowsAt 2655 2 = true := by decide +kernel
theorem rows2657 : rowsAt 2657 2 = true := by decide +kernel
theorem rows2659 : rowsAt 2659 2 = true := by decide +kernel
theorem rows2661 : rowsAt 2661 2 = true := by decide +kernel
theorem rows2663 : rowsAt 2663 2 = true := by decide +kernel
theorem rows2665 : rowsAt 2665 2 = true := by decide +kernel
theorem rows2667 : rowsAt 2667 2 = true := by decide +kernel

theorem part2653 : shared.Region MenuPage.config 2653 2655 0 2498 := region_at (by decide) rows2653 rfl
theorem part2655 : shared.Region MenuPage.config 2655 2657 0 2498 := region_at (by decide) rows2655 rfl
theorem part2657 : shared.Region MenuPage.config 2657 2659 0 2498 := region_at (by decide) rows2657 rfl
theorem part2659 : shared.Region MenuPage.config 2659 2661 0 2498 := region_at (by decide) rows2659 rfl
theorem part2661 : shared.Region MenuPage.config 2661 2663 0 2498 := region_at (by decide) rows2661 rfl
theorem part2663 : shared.Region MenuPage.config 2663 2665 0 2498 := region_at (by decide) rows2663 rfl
theorem part2665 : shared.Region MenuPage.config 2665 2667 0 2498 := region_at (by decide) rows2665 rfl
theorem part2667 : shared.Region MenuPage.config 2667 2669 0 2498 := region_at (by decide) rows2667 rfl

theorem to2657 : shared.Region MenuPage.config 2653 2657 0 2498 := part2653.rows part2655
theorem to2659 : shared.Region MenuPage.config 2653 2659 0 2498 := to2657.rows part2657
theorem to2661 : shared.Region MenuPage.config 2653 2661 0 2498 := to2659.rows part2659
theorem to2663 : shared.Region MenuPage.config 2653 2663 0 2498 := to2661.rows part2661
theorem to2665 : shared.Region MenuPage.config 2653 2665 0 2498 := to2663.rows part2663
theorem to2667 : shared.Region MenuPage.config 2653 2667 0 2498 := to2665.rows part2665

/-- All rows of this module. -/
theorem region2653 : shared.Region MenuPage.config 2653 2669 0 2498 := to2667.rows part2667

end Domino.Motif.TreeChart
