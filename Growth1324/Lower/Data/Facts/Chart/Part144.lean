module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2605 to 2620 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2605 : rowsAt 2605 2 = true := by decide +kernel
theorem rows2607 : rowsAt 2607 2 = true := by decide +kernel
theorem rows2609 : rowsAt 2609 2 = true := by decide +kernel
theorem rows2611 : rowsAt 2611 2 = true := by decide +kernel
theorem rows2613 : rowsAt 2613 2 = true := by decide +kernel
theorem rows2615 : rowsAt 2615 2 = true := by decide +kernel
theorem rows2617 : rowsAt 2617 2 = true := by decide +kernel
theorem rows2619 : rowsAt 2619 2 = true := by decide +kernel

theorem part2605 : shared.Region MenuPage.config 2605 2607 0 2498 := region_at (by decide) rows2605 rfl
theorem part2607 : shared.Region MenuPage.config 2607 2609 0 2498 := region_at (by decide) rows2607 rfl
theorem part2609 : shared.Region MenuPage.config 2609 2611 0 2498 := region_at (by decide) rows2609 rfl
theorem part2611 : shared.Region MenuPage.config 2611 2613 0 2498 := region_at (by decide) rows2611 rfl
theorem part2613 : shared.Region MenuPage.config 2613 2615 0 2498 := region_at (by decide) rows2613 rfl
theorem part2615 : shared.Region MenuPage.config 2615 2617 0 2498 := region_at (by decide) rows2615 rfl
theorem part2617 : shared.Region MenuPage.config 2617 2619 0 2498 := region_at (by decide) rows2617 rfl
theorem part2619 : shared.Region MenuPage.config 2619 2621 0 2498 := region_at (by decide) rows2619 rfl

theorem to2609 : shared.Region MenuPage.config 2605 2609 0 2498 := part2605.rows part2607
theorem to2611 : shared.Region MenuPage.config 2605 2611 0 2498 := to2609.rows part2609
theorem to2613 : shared.Region MenuPage.config 2605 2613 0 2498 := to2611.rows part2611
theorem to2615 : shared.Region MenuPage.config 2605 2615 0 2498 := to2613.rows part2613
theorem to2617 : shared.Region MenuPage.config 2605 2617 0 2498 := to2615.rows part2615
theorem to2619 : shared.Region MenuPage.config 2605 2619 0 2498 := to2617.rows part2617

/-- All rows of this module. -/
theorem region2605 : shared.Region MenuPage.config 2605 2621 0 2498 := to2619.rows part2619

end Domino.Motif.TreeChart
