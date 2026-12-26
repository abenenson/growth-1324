module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2125 to 2140 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2125 : rowsAt 2125 2 = true := by decide +kernel
theorem rows2127 : rowsAt 2127 2 = true := by decide +kernel
theorem rows2129 : rowsAt 2129 2 = true := by decide +kernel
theorem rows2131 : rowsAt 2131 2 = true := by decide +kernel
theorem rows2133 : rowsAt 2133 2 = true := by decide +kernel
theorem rows2135 : rowsAt 2135 2 = true := by decide +kernel
theorem rows2137 : rowsAt 2137 2 = true := by decide +kernel
theorem rows2139 : rowsAt 2139 2 = true := by decide +kernel

theorem part2125 : shared.Region MenuPage.config 2125 2127 0 2498 := region_at (by decide) rows2125 rfl
theorem part2127 : shared.Region MenuPage.config 2127 2129 0 2498 := region_at (by decide) rows2127 rfl
theorem part2129 : shared.Region MenuPage.config 2129 2131 0 2498 := region_at (by decide) rows2129 rfl
theorem part2131 : shared.Region MenuPage.config 2131 2133 0 2498 := region_at (by decide) rows2131 rfl
theorem part2133 : shared.Region MenuPage.config 2133 2135 0 2498 := region_at (by decide) rows2133 rfl
theorem part2135 : shared.Region MenuPage.config 2135 2137 0 2498 := region_at (by decide) rows2135 rfl
theorem part2137 : shared.Region MenuPage.config 2137 2139 0 2498 := region_at (by decide) rows2137 rfl
theorem part2139 : shared.Region MenuPage.config 2139 2141 0 2498 := region_at (by decide) rows2139 rfl

theorem to2129 : shared.Region MenuPage.config 2125 2129 0 2498 := part2125.rows part2127
theorem to2131 : shared.Region MenuPage.config 2125 2131 0 2498 := to2129.rows part2129
theorem to2133 : shared.Region MenuPage.config 2125 2133 0 2498 := to2131.rows part2131
theorem to2135 : shared.Region MenuPage.config 2125 2135 0 2498 := to2133.rows part2133
theorem to2137 : shared.Region MenuPage.config 2125 2137 0 2498 := to2135.rows part2135
theorem to2139 : shared.Region MenuPage.config 2125 2139 0 2498 := to2137.rows part2137

/-- All rows of this module. -/
theorem region2125 : shared.Region MenuPage.config 2125 2141 0 2498 := to2139.rows part2139

end Domino.Motif.TreeChart
