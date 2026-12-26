module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2797 to 2812 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2797 : rowsAt 2797 2 = true := by decide +kernel
theorem rows2799 : rowsAt 2799 2 = true := by decide +kernel
theorem rows2801 : rowsAt 2801 2 = true := by decide +kernel
theorem rows2803 : rowsAt 2803 2 = true := by decide +kernel
theorem rows2805 : rowsAt 2805 2 = true := by decide +kernel
theorem rows2807 : rowsAt 2807 2 = true := by decide +kernel
theorem rows2809 : rowsAt 2809 2 = true := by decide +kernel
theorem rows2811 : rowsAt 2811 2 = true := by decide +kernel

theorem part2797 : shared.Region MenuPage.config 2797 2799 0 2498 := region_at (by decide) rows2797 rfl
theorem part2799 : shared.Region MenuPage.config 2799 2801 0 2498 := region_at (by decide) rows2799 rfl
theorem part2801 : shared.Region MenuPage.config 2801 2803 0 2498 := region_at (by decide) rows2801 rfl
theorem part2803 : shared.Region MenuPage.config 2803 2805 0 2498 := region_at (by decide) rows2803 rfl
theorem part2805 : shared.Region MenuPage.config 2805 2807 0 2498 := region_at (by decide) rows2805 rfl
theorem part2807 : shared.Region MenuPage.config 2807 2809 0 2498 := region_at (by decide) rows2807 rfl
theorem part2809 : shared.Region MenuPage.config 2809 2811 0 2498 := region_at (by decide) rows2809 rfl
theorem part2811 : shared.Region MenuPage.config 2811 2813 0 2498 := region_at (by decide) rows2811 rfl

theorem to2801 : shared.Region MenuPage.config 2797 2801 0 2498 := part2797.rows part2799
theorem to2803 : shared.Region MenuPage.config 2797 2803 0 2498 := to2801.rows part2801
theorem to2805 : shared.Region MenuPage.config 2797 2805 0 2498 := to2803.rows part2803
theorem to2807 : shared.Region MenuPage.config 2797 2807 0 2498 := to2805.rows part2805
theorem to2809 : shared.Region MenuPage.config 2797 2809 0 2498 := to2807.rows part2807
theorem to2811 : shared.Region MenuPage.config 2797 2811 0 2498 := to2809.rows part2809

/-- All rows of this module. -/
theorem region2797 : shared.Region MenuPage.config 2797 2813 0 2498 := to2811.rows part2811

end Domino.Motif.TreeChart
