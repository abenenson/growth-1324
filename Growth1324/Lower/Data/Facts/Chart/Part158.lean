module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2829 to 2844 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2829 : rowsAt 2829 2 = true := by decide +kernel
theorem rows2831 : rowsAt 2831 2 = true := by decide +kernel
theorem rows2833 : rowsAt 2833 2 = true := by decide +kernel
theorem rows2835 : rowsAt 2835 2 = true := by decide +kernel
theorem rows2837 : rowsAt 2837 2 = true := by decide +kernel
theorem rows2839 : rowsAt 2839 2 = true := by decide +kernel
theorem rows2841 : rowsAt 2841 2 = true := by decide +kernel
theorem rows2843 : rowsAt 2843 2 = true := by decide +kernel

theorem part2829 : shared.Region MenuPage.config 2829 2831 0 2498 := region_at (by decide) rows2829 rfl
theorem part2831 : shared.Region MenuPage.config 2831 2833 0 2498 := region_at (by decide) rows2831 rfl
theorem part2833 : shared.Region MenuPage.config 2833 2835 0 2498 := region_at (by decide) rows2833 rfl
theorem part2835 : shared.Region MenuPage.config 2835 2837 0 2498 := region_at (by decide) rows2835 rfl
theorem part2837 : shared.Region MenuPage.config 2837 2839 0 2498 := region_at (by decide) rows2837 rfl
theorem part2839 : shared.Region MenuPage.config 2839 2841 0 2498 := region_at (by decide) rows2839 rfl
theorem part2841 : shared.Region MenuPage.config 2841 2843 0 2498 := region_at (by decide) rows2841 rfl
theorem part2843 : shared.Region MenuPage.config 2843 2845 0 2498 := region_at (by decide) rows2843 rfl

theorem to2833 : shared.Region MenuPage.config 2829 2833 0 2498 := part2829.rows part2831
theorem to2835 : shared.Region MenuPage.config 2829 2835 0 2498 := to2833.rows part2833
theorem to2837 : shared.Region MenuPage.config 2829 2837 0 2498 := to2835.rows part2835
theorem to2839 : shared.Region MenuPage.config 2829 2839 0 2498 := to2837.rows part2837
theorem to2841 : shared.Region MenuPage.config 2829 2841 0 2498 := to2839.rows part2839
theorem to2843 : shared.Region MenuPage.config 2829 2843 0 2498 := to2841.rows part2841

/-- All rows of this module. -/
theorem region2829 : shared.Region MenuPage.config 2829 2845 0 2498 := to2843.rows part2843

end Domino.Motif.TreeChart
