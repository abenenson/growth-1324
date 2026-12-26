module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2157 to 2172 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2157 : rowsAt 2157 2 = true := by decide +kernel
theorem rows2159 : rowsAt 2159 2 = true := by decide +kernel
theorem rows2161 : rowsAt 2161 2 = true := by decide +kernel
theorem rows2163 : rowsAt 2163 2 = true := by decide +kernel
theorem rows2165 : rowsAt 2165 2 = true := by decide +kernel
theorem rows2167 : rowsAt 2167 2 = true := by decide +kernel
theorem rows2169 : rowsAt 2169 2 = true := by decide +kernel
theorem rows2171 : rowsAt 2171 2 = true := by decide +kernel

theorem part2157 : shared.Region MenuPage.config 2157 2159 0 2498 := region_at (by decide) rows2157 rfl
theorem part2159 : shared.Region MenuPage.config 2159 2161 0 2498 := region_at (by decide) rows2159 rfl
theorem part2161 : shared.Region MenuPage.config 2161 2163 0 2498 := region_at (by decide) rows2161 rfl
theorem part2163 : shared.Region MenuPage.config 2163 2165 0 2498 := region_at (by decide) rows2163 rfl
theorem part2165 : shared.Region MenuPage.config 2165 2167 0 2498 := region_at (by decide) rows2165 rfl
theorem part2167 : shared.Region MenuPage.config 2167 2169 0 2498 := region_at (by decide) rows2167 rfl
theorem part2169 : shared.Region MenuPage.config 2169 2171 0 2498 := region_at (by decide) rows2169 rfl
theorem part2171 : shared.Region MenuPage.config 2171 2173 0 2498 := region_at (by decide) rows2171 rfl

theorem to2161 : shared.Region MenuPage.config 2157 2161 0 2498 := part2157.rows part2159
theorem to2163 : shared.Region MenuPage.config 2157 2163 0 2498 := to2161.rows part2161
theorem to2165 : shared.Region MenuPage.config 2157 2165 0 2498 := to2163.rows part2163
theorem to2167 : shared.Region MenuPage.config 2157 2167 0 2498 := to2165.rows part2165
theorem to2169 : shared.Region MenuPage.config 2157 2169 0 2498 := to2167.rows part2167
theorem to2171 : shared.Region MenuPage.config 2157 2171 0 2498 := to2169.rows part2169

/-- All rows of this module. -/
theorem region2157 : shared.Region MenuPage.config 2157 2173 0 2498 := to2171.rows part2171

end Domino.Motif.TreeChart
