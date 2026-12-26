module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2845 to 2860 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2845 : rowsAt 2845 2 = true := by decide +kernel
theorem rows2847 : rowsAt 2847 2 = true := by decide +kernel
theorem rows2849 : rowsAt 2849 2 = true := by decide +kernel
theorem rows2851 : rowsAt 2851 2 = true := by decide +kernel
theorem rows2853 : rowsAt 2853 2 = true := by decide +kernel
theorem rows2855 : rowsAt 2855 2 = true := by decide +kernel
theorem rows2857 : rowsAt 2857 2 = true := by decide +kernel
theorem rows2859 : rowsAt 2859 2 = true := by decide +kernel

theorem part2845 : shared.Region MenuPage.config 2845 2847 0 2498 := region_at (by decide) rows2845 rfl
theorem part2847 : shared.Region MenuPage.config 2847 2849 0 2498 := region_at (by decide) rows2847 rfl
theorem part2849 : shared.Region MenuPage.config 2849 2851 0 2498 := region_at (by decide) rows2849 rfl
theorem part2851 : shared.Region MenuPage.config 2851 2853 0 2498 := region_at (by decide) rows2851 rfl
theorem part2853 : shared.Region MenuPage.config 2853 2855 0 2498 := region_at (by decide) rows2853 rfl
theorem part2855 : shared.Region MenuPage.config 2855 2857 0 2498 := region_at (by decide) rows2855 rfl
theorem part2857 : shared.Region MenuPage.config 2857 2859 0 2498 := region_at (by decide) rows2857 rfl
theorem part2859 : shared.Region MenuPage.config 2859 2861 0 2498 := region_at (by decide) rows2859 rfl

theorem to2849 : shared.Region MenuPage.config 2845 2849 0 2498 := part2845.rows part2847
theorem to2851 : shared.Region MenuPage.config 2845 2851 0 2498 := to2849.rows part2849
theorem to2853 : shared.Region MenuPage.config 2845 2853 0 2498 := to2851.rows part2851
theorem to2855 : shared.Region MenuPage.config 2845 2855 0 2498 := to2853.rows part2853
theorem to2857 : shared.Region MenuPage.config 2845 2857 0 2498 := to2855.rows part2855
theorem to2859 : shared.Region MenuPage.config 2845 2859 0 2498 := to2857.rows part2857

/-- All rows of this module. -/
theorem region2845 : shared.Region MenuPage.config 2845 2861 0 2498 := to2859.rows part2859

end Domino.Motif.TreeChart
