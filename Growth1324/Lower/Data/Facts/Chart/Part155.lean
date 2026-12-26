module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2781 to 2796 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2781 : rowsAt 2781 2 = true := by decide +kernel
theorem rows2783 : rowsAt 2783 2 = true := by decide +kernel
theorem rows2785 : rowsAt 2785 2 = true := by decide +kernel
theorem rows2787 : rowsAt 2787 2 = true := by decide +kernel
theorem rows2789 : rowsAt 2789 2 = true := by decide +kernel
theorem rows2791 : rowsAt 2791 2 = true := by decide +kernel
theorem rows2793 : rowsAt 2793 2 = true := by decide +kernel
theorem rows2795 : rowsAt 2795 2 = true := by decide +kernel

theorem part2781 : shared.Region MenuPage.config 2781 2783 0 2498 := region_at (by decide) rows2781 rfl
theorem part2783 : shared.Region MenuPage.config 2783 2785 0 2498 := region_at (by decide) rows2783 rfl
theorem part2785 : shared.Region MenuPage.config 2785 2787 0 2498 := region_at (by decide) rows2785 rfl
theorem part2787 : shared.Region MenuPage.config 2787 2789 0 2498 := region_at (by decide) rows2787 rfl
theorem part2789 : shared.Region MenuPage.config 2789 2791 0 2498 := region_at (by decide) rows2789 rfl
theorem part2791 : shared.Region MenuPage.config 2791 2793 0 2498 := region_at (by decide) rows2791 rfl
theorem part2793 : shared.Region MenuPage.config 2793 2795 0 2498 := region_at (by decide) rows2793 rfl
theorem part2795 : shared.Region MenuPage.config 2795 2797 0 2498 := region_at (by decide) rows2795 rfl

theorem to2785 : shared.Region MenuPage.config 2781 2785 0 2498 := part2781.rows part2783
theorem to2787 : shared.Region MenuPage.config 2781 2787 0 2498 := to2785.rows part2785
theorem to2789 : shared.Region MenuPage.config 2781 2789 0 2498 := to2787.rows part2787
theorem to2791 : shared.Region MenuPage.config 2781 2791 0 2498 := to2789.rows part2789
theorem to2793 : shared.Region MenuPage.config 2781 2793 0 2498 := to2791.rows part2791
theorem to2795 : shared.Region MenuPage.config 2781 2795 0 2498 := to2793.rows part2793

/-- All rows of this module. -/
theorem region2781 : shared.Region MenuPage.config 2781 2797 0 2498 := to2795.rows part2795

end Domino.Motif.TreeChart
