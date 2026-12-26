module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2189 to 2204 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2189 : rowsAt 2189 2 = true := by decide +kernel
theorem rows2191 : rowsAt 2191 2 = true := by decide +kernel
theorem rows2193 : rowsAt 2193 2 = true := by decide +kernel
theorem rows2195 : rowsAt 2195 2 = true := by decide +kernel
theorem rows2197 : rowsAt 2197 2 = true := by decide +kernel
theorem rows2199 : rowsAt 2199 2 = true := by decide +kernel
theorem rows2201 : rowsAt 2201 2 = true := by decide +kernel
theorem rows2203 : rowsAt 2203 2 = true := by decide +kernel

theorem part2189 : shared.Region MenuPage.config 2189 2191 0 2498 := region_at (by decide) rows2189 rfl
theorem part2191 : shared.Region MenuPage.config 2191 2193 0 2498 := region_at (by decide) rows2191 rfl
theorem part2193 : shared.Region MenuPage.config 2193 2195 0 2498 := region_at (by decide) rows2193 rfl
theorem part2195 : shared.Region MenuPage.config 2195 2197 0 2498 := region_at (by decide) rows2195 rfl
theorem part2197 : shared.Region MenuPage.config 2197 2199 0 2498 := region_at (by decide) rows2197 rfl
theorem part2199 : shared.Region MenuPage.config 2199 2201 0 2498 := region_at (by decide) rows2199 rfl
theorem part2201 : shared.Region MenuPage.config 2201 2203 0 2498 := region_at (by decide) rows2201 rfl
theorem part2203 : shared.Region MenuPage.config 2203 2205 0 2498 := region_at (by decide) rows2203 rfl

theorem to2193 : shared.Region MenuPage.config 2189 2193 0 2498 := part2189.rows part2191
theorem to2195 : shared.Region MenuPage.config 2189 2195 0 2498 := to2193.rows part2193
theorem to2197 : shared.Region MenuPage.config 2189 2197 0 2498 := to2195.rows part2195
theorem to2199 : shared.Region MenuPage.config 2189 2199 0 2498 := to2197.rows part2197
theorem to2201 : shared.Region MenuPage.config 2189 2201 0 2498 := to2199.rows part2199
theorem to2203 : shared.Region MenuPage.config 2189 2203 0 2498 := to2201.rows part2201

/-- All rows of this module. -/
theorem region2189 : shared.Region MenuPage.config 2189 2205 0 2498 := to2203.rows part2203

end Domino.Motif.TreeChart
