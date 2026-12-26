module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2621 to 2636 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2621 : rowsAt 2621 2 = true := by decide +kernel
theorem rows2623 : rowsAt 2623 2 = true := by decide +kernel
theorem rows2625 : rowsAt 2625 2 = true := by decide +kernel
theorem rows2627 : rowsAt 2627 2 = true := by decide +kernel
theorem rows2629 : rowsAt 2629 2 = true := by decide +kernel
theorem rows2631 : rowsAt 2631 2 = true := by decide +kernel
theorem rows2633 : rowsAt 2633 2 = true := by decide +kernel
theorem rows2635 : rowsAt 2635 2 = true := by decide +kernel

theorem part2621 : shared.Region MenuPage.config 2621 2623 0 2498 := region_at (by decide) rows2621 rfl
theorem part2623 : shared.Region MenuPage.config 2623 2625 0 2498 := region_at (by decide) rows2623 rfl
theorem part2625 : shared.Region MenuPage.config 2625 2627 0 2498 := region_at (by decide) rows2625 rfl
theorem part2627 : shared.Region MenuPage.config 2627 2629 0 2498 := region_at (by decide) rows2627 rfl
theorem part2629 : shared.Region MenuPage.config 2629 2631 0 2498 := region_at (by decide) rows2629 rfl
theorem part2631 : shared.Region MenuPage.config 2631 2633 0 2498 := region_at (by decide) rows2631 rfl
theorem part2633 : shared.Region MenuPage.config 2633 2635 0 2498 := region_at (by decide) rows2633 rfl
theorem part2635 : shared.Region MenuPage.config 2635 2637 0 2498 := region_at (by decide) rows2635 rfl

theorem to2625 : shared.Region MenuPage.config 2621 2625 0 2498 := part2621.rows part2623
theorem to2627 : shared.Region MenuPage.config 2621 2627 0 2498 := to2625.rows part2625
theorem to2629 : shared.Region MenuPage.config 2621 2629 0 2498 := to2627.rows part2627
theorem to2631 : shared.Region MenuPage.config 2621 2631 0 2498 := to2629.rows part2629
theorem to2633 : shared.Region MenuPage.config 2621 2633 0 2498 := to2631.rows part2631
theorem to2635 : shared.Region MenuPage.config 2621 2635 0 2498 := to2633.rows part2633

/-- All rows of this module. -/
theorem region2621 : shared.Region MenuPage.config 2621 2637 0 2498 := to2635.rows part2635

end Domino.Motif.TreeChart
