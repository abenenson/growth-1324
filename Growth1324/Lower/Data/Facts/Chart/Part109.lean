module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2045 to 2060 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2045 : rowsAt 2045 2 = true := by decide +kernel
theorem rows2047 : rowsAt 2047 2 = true := by decide +kernel
theorem rows2049 : rowsAt 2049 2 = true := by decide +kernel
theorem rows2051 : rowsAt 2051 2 = true := by decide +kernel
theorem rows2053 : rowsAt 2053 2 = true := by decide +kernel
theorem rows2055 : rowsAt 2055 2 = true := by decide +kernel
theorem rows2057 : rowsAt 2057 2 = true := by decide +kernel
theorem rows2059 : rowsAt 2059 2 = true := by decide +kernel

theorem part2045 : shared.Region MenuPage.config 2045 2047 0 2498 := region_at (by decide) rows2045 rfl
theorem part2047 : shared.Region MenuPage.config 2047 2049 0 2498 := region_at (by decide) rows2047 rfl
theorem part2049 : shared.Region MenuPage.config 2049 2051 0 2498 := region_at (by decide) rows2049 rfl
theorem part2051 : shared.Region MenuPage.config 2051 2053 0 2498 := region_at (by decide) rows2051 rfl
theorem part2053 : shared.Region MenuPage.config 2053 2055 0 2498 := region_at (by decide) rows2053 rfl
theorem part2055 : shared.Region MenuPage.config 2055 2057 0 2498 := region_at (by decide) rows2055 rfl
theorem part2057 : shared.Region MenuPage.config 2057 2059 0 2498 := region_at (by decide) rows2057 rfl
theorem part2059 : shared.Region MenuPage.config 2059 2061 0 2498 := region_at (by decide) rows2059 rfl

theorem to2049 : shared.Region MenuPage.config 2045 2049 0 2498 := part2045.rows part2047
theorem to2051 : shared.Region MenuPage.config 2045 2051 0 2498 := to2049.rows part2049
theorem to2053 : shared.Region MenuPage.config 2045 2053 0 2498 := to2051.rows part2051
theorem to2055 : shared.Region MenuPage.config 2045 2055 0 2498 := to2053.rows part2053
theorem to2057 : shared.Region MenuPage.config 2045 2057 0 2498 := to2055.rows part2055
theorem to2059 : shared.Region MenuPage.config 2045 2059 0 2498 := to2057.rows part2057

/-- All rows of this module. -/
theorem region2045 : shared.Region MenuPage.config 2045 2061 0 2498 := to2059.rows part2059

end Domino.Motif.TreeChart
