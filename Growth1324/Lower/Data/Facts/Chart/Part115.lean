module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2141 to 2156 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2141 : rowsAt 2141 2 = true := by decide +kernel
theorem rows2143 : rowsAt 2143 2 = true := by decide +kernel
theorem rows2145 : rowsAt 2145 2 = true := by decide +kernel
theorem rows2147 : rowsAt 2147 2 = true := by decide +kernel
theorem rows2149 : rowsAt 2149 2 = true := by decide +kernel
theorem rows2151 : rowsAt 2151 2 = true := by decide +kernel
theorem rows2153 : rowsAt 2153 2 = true := by decide +kernel
theorem rows2155 : rowsAt 2155 2 = true := by decide +kernel

theorem part2141 : shared.Region MenuPage.config 2141 2143 0 2498 := region_at (by decide) rows2141 rfl
theorem part2143 : shared.Region MenuPage.config 2143 2145 0 2498 := region_at (by decide) rows2143 rfl
theorem part2145 : shared.Region MenuPage.config 2145 2147 0 2498 := region_at (by decide) rows2145 rfl
theorem part2147 : shared.Region MenuPage.config 2147 2149 0 2498 := region_at (by decide) rows2147 rfl
theorem part2149 : shared.Region MenuPage.config 2149 2151 0 2498 := region_at (by decide) rows2149 rfl
theorem part2151 : shared.Region MenuPage.config 2151 2153 0 2498 := region_at (by decide) rows2151 rfl
theorem part2153 : shared.Region MenuPage.config 2153 2155 0 2498 := region_at (by decide) rows2153 rfl
theorem part2155 : shared.Region MenuPage.config 2155 2157 0 2498 := region_at (by decide) rows2155 rfl

theorem to2145 : shared.Region MenuPage.config 2141 2145 0 2498 := part2141.rows part2143
theorem to2147 : shared.Region MenuPage.config 2141 2147 0 2498 := to2145.rows part2145
theorem to2149 : shared.Region MenuPage.config 2141 2149 0 2498 := to2147.rows part2147
theorem to2151 : shared.Region MenuPage.config 2141 2151 0 2498 := to2149.rows part2149
theorem to2153 : shared.Region MenuPage.config 2141 2153 0 2498 := to2151.rows part2151
theorem to2155 : shared.Region MenuPage.config 2141 2155 0 2498 := to2153.rows part2153

/-- All rows of this module. -/
theorem region2141 : shared.Region MenuPage.config 2141 2157 0 2498 := to2155.rows part2155

end Domino.Motif.TreeChart
