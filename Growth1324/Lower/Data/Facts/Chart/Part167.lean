module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2973 to 2988 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2973 : rowsAt 2973 2 = true := by decide +kernel
theorem rows2975 : rowsAt 2975 2 = true := by decide +kernel
theorem rows2977 : rowsAt 2977 2 = true := by decide +kernel
theorem rows2979 : rowsAt 2979 2 = true := by decide +kernel
theorem rows2981 : rowsAt 2981 2 = true := by decide +kernel
theorem rows2983 : rowsAt 2983 2 = true := by decide +kernel
theorem rows2985 : rowsAt 2985 2 = true := by decide +kernel
theorem rows2987 : rowsAt 2987 2 = true := by decide +kernel

theorem part2973 : shared.Region MenuPage.config 2973 2975 0 2498 := region_at (by decide) rows2973 rfl
theorem part2975 : shared.Region MenuPage.config 2975 2977 0 2498 := region_at (by decide) rows2975 rfl
theorem part2977 : shared.Region MenuPage.config 2977 2979 0 2498 := region_at (by decide) rows2977 rfl
theorem part2979 : shared.Region MenuPage.config 2979 2981 0 2498 := region_at (by decide) rows2979 rfl
theorem part2981 : shared.Region MenuPage.config 2981 2983 0 2498 := region_at (by decide) rows2981 rfl
theorem part2983 : shared.Region MenuPage.config 2983 2985 0 2498 := region_at (by decide) rows2983 rfl
theorem part2985 : shared.Region MenuPage.config 2985 2987 0 2498 := region_at (by decide) rows2985 rfl
theorem part2987 : shared.Region MenuPage.config 2987 2989 0 2498 := region_at (by decide) rows2987 rfl

theorem to2977 : shared.Region MenuPage.config 2973 2977 0 2498 := part2973.rows part2975
theorem to2979 : shared.Region MenuPage.config 2973 2979 0 2498 := to2977.rows part2977
theorem to2981 : shared.Region MenuPage.config 2973 2981 0 2498 := to2979.rows part2979
theorem to2983 : shared.Region MenuPage.config 2973 2983 0 2498 := to2981.rows part2981
theorem to2985 : shared.Region MenuPage.config 2973 2985 0 2498 := to2983.rows part2983
theorem to2987 : shared.Region MenuPage.config 2973 2987 0 2498 := to2985.rows part2985

/-- All rows of this module. -/
theorem region2973 : shared.Region MenuPage.config 2973 2989 0 2498 := to2987.rows part2987

end Domino.Motif.TreeChart
