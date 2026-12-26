module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2061 to 2076 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2061 : rowsAt 2061 2 = true := by decide +kernel
theorem rows2063 : rowsAt 2063 2 = true := by decide +kernel
theorem rows2065 : rowsAt 2065 2 = true := by decide +kernel
theorem rows2067 : rowsAt 2067 2 = true := by decide +kernel
theorem rows2069 : rowsAt 2069 2 = true := by decide +kernel
theorem rows2071 : rowsAt 2071 2 = true := by decide +kernel
theorem rows2073 : rowsAt 2073 2 = true := by decide +kernel
theorem rows2075 : rowsAt 2075 2 = true := by decide +kernel

theorem part2061 : shared.Region MenuPage.config 2061 2063 0 2498 := region_at (by decide) rows2061 rfl
theorem part2063 : shared.Region MenuPage.config 2063 2065 0 2498 := region_at (by decide) rows2063 rfl
theorem part2065 : shared.Region MenuPage.config 2065 2067 0 2498 := region_at (by decide) rows2065 rfl
theorem part2067 : shared.Region MenuPage.config 2067 2069 0 2498 := region_at (by decide) rows2067 rfl
theorem part2069 : shared.Region MenuPage.config 2069 2071 0 2498 := region_at (by decide) rows2069 rfl
theorem part2071 : shared.Region MenuPage.config 2071 2073 0 2498 := region_at (by decide) rows2071 rfl
theorem part2073 : shared.Region MenuPage.config 2073 2075 0 2498 := region_at (by decide) rows2073 rfl
theorem part2075 : shared.Region MenuPage.config 2075 2077 0 2498 := region_at (by decide) rows2075 rfl

theorem to2065 : shared.Region MenuPage.config 2061 2065 0 2498 := part2061.rows part2063
theorem to2067 : shared.Region MenuPage.config 2061 2067 0 2498 := to2065.rows part2065
theorem to2069 : shared.Region MenuPage.config 2061 2069 0 2498 := to2067.rows part2067
theorem to2071 : shared.Region MenuPage.config 2061 2071 0 2498 := to2069.rows part2069
theorem to2073 : shared.Region MenuPage.config 2061 2073 0 2498 := to2071.rows part2071
theorem to2075 : shared.Region MenuPage.config 2061 2075 0 2498 := to2073.rows part2073

/-- All rows of this module. -/
theorem region2061 : shared.Region MenuPage.config 2061 2077 0 2498 := to2075.rows part2075

end Domino.Motif.TreeChart
