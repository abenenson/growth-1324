module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2109 to 2124 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2109 : rowsAt 2109 2 = true := by decide +kernel
theorem rows2111 : rowsAt 2111 2 = true := by decide +kernel
theorem rows2113 : rowsAt 2113 2 = true := by decide +kernel
theorem rows2115 : rowsAt 2115 2 = true := by decide +kernel
theorem rows2117 : rowsAt 2117 2 = true := by decide +kernel
theorem rows2119 : rowsAt 2119 2 = true := by decide +kernel
theorem rows2121 : rowsAt 2121 2 = true := by decide +kernel
theorem rows2123 : rowsAt 2123 2 = true := by decide +kernel

theorem part2109 : shared.Region MenuPage.config 2109 2111 0 2498 := region_at (by decide) rows2109 rfl
theorem part2111 : shared.Region MenuPage.config 2111 2113 0 2498 := region_at (by decide) rows2111 rfl
theorem part2113 : shared.Region MenuPage.config 2113 2115 0 2498 := region_at (by decide) rows2113 rfl
theorem part2115 : shared.Region MenuPage.config 2115 2117 0 2498 := region_at (by decide) rows2115 rfl
theorem part2117 : shared.Region MenuPage.config 2117 2119 0 2498 := region_at (by decide) rows2117 rfl
theorem part2119 : shared.Region MenuPage.config 2119 2121 0 2498 := region_at (by decide) rows2119 rfl
theorem part2121 : shared.Region MenuPage.config 2121 2123 0 2498 := region_at (by decide) rows2121 rfl
theorem part2123 : shared.Region MenuPage.config 2123 2125 0 2498 := region_at (by decide) rows2123 rfl

theorem to2113 : shared.Region MenuPage.config 2109 2113 0 2498 := part2109.rows part2111
theorem to2115 : shared.Region MenuPage.config 2109 2115 0 2498 := to2113.rows part2113
theorem to2117 : shared.Region MenuPage.config 2109 2117 0 2498 := to2115.rows part2115
theorem to2119 : shared.Region MenuPage.config 2109 2119 0 2498 := to2117.rows part2117
theorem to2121 : shared.Region MenuPage.config 2109 2121 0 2498 := to2119.rows part2119
theorem to2123 : shared.Region MenuPage.config 2109 2123 0 2498 := to2121.rows part2121

/-- All rows of this module. -/
theorem region2109 : shared.Region MenuPage.config 2109 2125 0 2498 := to2123.rows part2123

end Domino.Motif.TreeChart
