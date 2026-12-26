module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2893 to 2908 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2893 : rowsAt 2893 2 = true := by decide +kernel
theorem rows2895 : rowsAt 2895 2 = true := by decide +kernel
theorem rows2897 : rowsAt 2897 2 = true := by decide +kernel
theorem rows2899 : rowsAt 2899 2 = true := by decide +kernel
theorem rows2901 : rowsAt 2901 2 = true := by decide +kernel
theorem rows2903 : rowsAt 2903 2 = true := by decide +kernel
theorem rows2905 : rowsAt 2905 2 = true := by decide +kernel
theorem rows2907 : rowsAt 2907 2 = true := by decide +kernel

theorem part2893 : shared.Region MenuPage.config 2893 2895 0 2498 := region_at (by decide) rows2893 rfl
theorem part2895 : shared.Region MenuPage.config 2895 2897 0 2498 := region_at (by decide) rows2895 rfl
theorem part2897 : shared.Region MenuPage.config 2897 2899 0 2498 := region_at (by decide) rows2897 rfl
theorem part2899 : shared.Region MenuPage.config 2899 2901 0 2498 := region_at (by decide) rows2899 rfl
theorem part2901 : shared.Region MenuPage.config 2901 2903 0 2498 := region_at (by decide) rows2901 rfl
theorem part2903 : shared.Region MenuPage.config 2903 2905 0 2498 := region_at (by decide) rows2903 rfl
theorem part2905 : shared.Region MenuPage.config 2905 2907 0 2498 := region_at (by decide) rows2905 rfl
theorem part2907 : shared.Region MenuPage.config 2907 2909 0 2498 := region_at (by decide) rows2907 rfl

theorem to2897 : shared.Region MenuPage.config 2893 2897 0 2498 := part2893.rows part2895
theorem to2899 : shared.Region MenuPage.config 2893 2899 0 2498 := to2897.rows part2897
theorem to2901 : shared.Region MenuPage.config 2893 2901 0 2498 := to2899.rows part2899
theorem to2903 : shared.Region MenuPage.config 2893 2903 0 2498 := to2901.rows part2901
theorem to2905 : shared.Region MenuPage.config 2893 2905 0 2498 := to2903.rows part2903
theorem to2907 : shared.Region MenuPage.config 2893 2907 0 2498 := to2905.rows part2905

/-- All rows of this module. -/
theorem region2893 : shared.Region MenuPage.config 2893 2909 0 2498 := to2907.rows part2907

end Domino.Motif.TreeChart
