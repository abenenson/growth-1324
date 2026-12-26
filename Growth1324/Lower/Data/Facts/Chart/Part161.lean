module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2877 to 2892 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2877 : rowsAt 2877 2 = true := by decide +kernel
theorem rows2879 : rowsAt 2879 2 = true := by decide +kernel
theorem rows2881 : rowsAt 2881 2 = true := by decide +kernel
theorem rows2883 : rowsAt 2883 2 = true := by decide +kernel
theorem rows2885 : rowsAt 2885 2 = true := by decide +kernel
theorem rows2887 : rowsAt 2887 2 = true := by decide +kernel
theorem rows2889 : rowsAt 2889 2 = true := by decide +kernel
theorem rows2891 : rowsAt 2891 2 = true := by decide +kernel

theorem part2877 : shared.Region MenuPage.config 2877 2879 0 2498 := region_at (by decide) rows2877 rfl
theorem part2879 : shared.Region MenuPage.config 2879 2881 0 2498 := region_at (by decide) rows2879 rfl
theorem part2881 : shared.Region MenuPage.config 2881 2883 0 2498 := region_at (by decide) rows2881 rfl
theorem part2883 : shared.Region MenuPage.config 2883 2885 0 2498 := region_at (by decide) rows2883 rfl
theorem part2885 : shared.Region MenuPage.config 2885 2887 0 2498 := region_at (by decide) rows2885 rfl
theorem part2887 : shared.Region MenuPage.config 2887 2889 0 2498 := region_at (by decide) rows2887 rfl
theorem part2889 : shared.Region MenuPage.config 2889 2891 0 2498 := region_at (by decide) rows2889 rfl
theorem part2891 : shared.Region MenuPage.config 2891 2893 0 2498 := region_at (by decide) rows2891 rfl

theorem to2881 : shared.Region MenuPage.config 2877 2881 0 2498 := part2877.rows part2879
theorem to2883 : shared.Region MenuPage.config 2877 2883 0 2498 := to2881.rows part2881
theorem to2885 : shared.Region MenuPage.config 2877 2885 0 2498 := to2883.rows part2883
theorem to2887 : shared.Region MenuPage.config 2877 2887 0 2498 := to2885.rows part2885
theorem to2889 : shared.Region MenuPage.config 2877 2889 0 2498 := to2887.rows part2887
theorem to2891 : shared.Region MenuPage.config 2877 2891 0 2498 := to2889.rows part2889

/-- All rows of this module. -/
theorem region2877 : shared.Region MenuPage.config 2877 2893 0 2498 := to2891.rows part2891

end Domino.Motif.TreeChart
