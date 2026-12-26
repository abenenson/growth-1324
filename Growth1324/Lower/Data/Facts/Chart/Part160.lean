module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2861 to 2876 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2861 : rowsAt 2861 2 = true := by decide +kernel
theorem rows2863 : rowsAt 2863 2 = true := by decide +kernel
theorem rows2865 : rowsAt 2865 2 = true := by decide +kernel
theorem rows2867 : rowsAt 2867 2 = true := by decide +kernel
theorem rows2869 : rowsAt 2869 2 = true := by decide +kernel
theorem rows2871 : rowsAt 2871 2 = true := by decide +kernel
theorem rows2873 : rowsAt 2873 2 = true := by decide +kernel
theorem rows2875 : rowsAt 2875 2 = true := by decide +kernel

theorem part2861 : shared.Region MenuPage.config 2861 2863 0 2498 := region_at (by decide) rows2861 rfl
theorem part2863 : shared.Region MenuPage.config 2863 2865 0 2498 := region_at (by decide) rows2863 rfl
theorem part2865 : shared.Region MenuPage.config 2865 2867 0 2498 := region_at (by decide) rows2865 rfl
theorem part2867 : shared.Region MenuPage.config 2867 2869 0 2498 := region_at (by decide) rows2867 rfl
theorem part2869 : shared.Region MenuPage.config 2869 2871 0 2498 := region_at (by decide) rows2869 rfl
theorem part2871 : shared.Region MenuPage.config 2871 2873 0 2498 := region_at (by decide) rows2871 rfl
theorem part2873 : shared.Region MenuPage.config 2873 2875 0 2498 := region_at (by decide) rows2873 rfl
theorem part2875 : shared.Region MenuPage.config 2875 2877 0 2498 := region_at (by decide) rows2875 rfl

theorem to2865 : shared.Region MenuPage.config 2861 2865 0 2498 := part2861.rows part2863
theorem to2867 : shared.Region MenuPage.config 2861 2867 0 2498 := to2865.rows part2865
theorem to2869 : shared.Region MenuPage.config 2861 2869 0 2498 := to2867.rows part2867
theorem to2871 : shared.Region MenuPage.config 2861 2871 0 2498 := to2869.rows part2869
theorem to2873 : shared.Region MenuPage.config 2861 2873 0 2498 := to2871.rows part2871
theorem to2875 : shared.Region MenuPage.config 2861 2875 0 2498 := to2873.rows part2873

/-- All rows of this module. -/
theorem region2861 : shared.Region MenuPage.config 2861 2877 0 2498 := to2875.rows part2875

end Domino.Motif.TreeChart
