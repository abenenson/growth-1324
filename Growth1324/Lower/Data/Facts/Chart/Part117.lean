module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2173 to 2188 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2173 : rowsAt 2173 2 = true := by decide +kernel
theorem rows2175 : rowsAt 2175 2 = true := by decide +kernel
theorem rows2177 : rowsAt 2177 2 = true := by decide +kernel
theorem rows2179 : rowsAt 2179 2 = true := by decide +kernel
theorem rows2181 : rowsAt 2181 2 = true := by decide +kernel
theorem rows2183 : rowsAt 2183 2 = true := by decide +kernel
theorem rows2185 : rowsAt 2185 2 = true := by decide +kernel
theorem rows2187 : rowsAt 2187 2 = true := by decide +kernel

theorem part2173 : shared.Region MenuPage.config 2173 2175 0 2498 := region_at (by decide) rows2173 rfl
theorem part2175 : shared.Region MenuPage.config 2175 2177 0 2498 := region_at (by decide) rows2175 rfl
theorem part2177 : shared.Region MenuPage.config 2177 2179 0 2498 := region_at (by decide) rows2177 rfl
theorem part2179 : shared.Region MenuPage.config 2179 2181 0 2498 := region_at (by decide) rows2179 rfl
theorem part2181 : shared.Region MenuPage.config 2181 2183 0 2498 := region_at (by decide) rows2181 rfl
theorem part2183 : shared.Region MenuPage.config 2183 2185 0 2498 := region_at (by decide) rows2183 rfl
theorem part2185 : shared.Region MenuPage.config 2185 2187 0 2498 := region_at (by decide) rows2185 rfl
theorem part2187 : shared.Region MenuPage.config 2187 2189 0 2498 := region_at (by decide) rows2187 rfl

theorem to2177 : shared.Region MenuPage.config 2173 2177 0 2498 := part2173.rows part2175
theorem to2179 : shared.Region MenuPage.config 2173 2179 0 2498 := to2177.rows part2177
theorem to2181 : shared.Region MenuPage.config 2173 2181 0 2498 := to2179.rows part2179
theorem to2183 : shared.Region MenuPage.config 2173 2183 0 2498 := to2181.rows part2181
theorem to2185 : shared.Region MenuPage.config 2173 2185 0 2498 := to2183.rows part2183
theorem to2187 : shared.Region MenuPage.config 2173 2187 0 2498 := to2185.rows part2185

/-- All rows of this module. -/
theorem region2173 : shared.Region MenuPage.config 2173 2189 0 2498 := to2187.rows part2187

end Domino.Motif.TreeChart
