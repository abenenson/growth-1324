module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2029 to 2044 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2029 : rowsAt 2029 2 = true := by decide +kernel
theorem rows2031 : rowsAt 2031 2 = true := by decide +kernel
theorem rows2033 : rowsAt 2033 2 = true := by decide +kernel
theorem rows2035 : rowsAt 2035 2 = true := by decide +kernel
theorem rows2037 : rowsAt 2037 2 = true := by decide +kernel
theorem rows2039 : rowsAt 2039 2 = true := by decide +kernel
theorem rows2041 : rowsAt 2041 2 = true := by decide +kernel
theorem rows2043 : rowsAt 2043 2 = true := by decide +kernel

theorem part2029 : shared.Region MenuPage.config 2029 2031 0 2498 := region_at (by decide) rows2029 rfl
theorem part2031 : shared.Region MenuPage.config 2031 2033 0 2498 := region_at (by decide) rows2031 rfl
theorem part2033 : shared.Region MenuPage.config 2033 2035 0 2498 := region_at (by decide) rows2033 rfl
theorem part2035 : shared.Region MenuPage.config 2035 2037 0 2498 := region_at (by decide) rows2035 rfl
theorem part2037 : shared.Region MenuPage.config 2037 2039 0 2498 := region_at (by decide) rows2037 rfl
theorem part2039 : shared.Region MenuPage.config 2039 2041 0 2498 := region_at (by decide) rows2039 rfl
theorem part2041 : shared.Region MenuPage.config 2041 2043 0 2498 := region_at (by decide) rows2041 rfl
theorem part2043 : shared.Region MenuPage.config 2043 2045 0 2498 := region_at (by decide) rows2043 rfl

theorem to2033 : shared.Region MenuPage.config 2029 2033 0 2498 := part2029.rows part2031
theorem to2035 : shared.Region MenuPage.config 2029 2035 0 2498 := to2033.rows part2033
theorem to2037 : shared.Region MenuPage.config 2029 2037 0 2498 := to2035.rows part2035
theorem to2039 : shared.Region MenuPage.config 2029 2039 0 2498 := to2037.rows part2037
theorem to2041 : shared.Region MenuPage.config 2029 2041 0 2498 := to2039.rows part2039
theorem to2043 : shared.Region MenuPage.config 2029 2043 0 2498 := to2041.rows part2041

/-- All rows of this module. -/
theorem region2029 : shared.Region MenuPage.config 2029 2045 0 2498 := to2043.rows part2043

end Domino.Motif.TreeChart
