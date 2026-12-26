module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2205 to 2220 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2205 : rowsAt 2205 2 = true := by decide +kernel
theorem rows2207 : rowsAt 2207 2 = true := by decide +kernel
theorem rows2209 : rowsAt 2209 2 = true := by decide +kernel
theorem rows2211 : rowsAt 2211 2 = true := by decide +kernel
theorem rows2213 : rowsAt 2213 2 = true := by decide +kernel
theorem rows2215 : rowsAt 2215 2 = true := by decide +kernel
theorem rows2217 : rowsAt 2217 2 = true := by decide +kernel
theorem rows2219 : rowsAt 2219 2 = true := by decide +kernel

theorem part2205 : shared.Region MenuPage.config 2205 2207 0 2498 := region_at (by decide) rows2205 rfl
theorem part2207 : shared.Region MenuPage.config 2207 2209 0 2498 := region_at (by decide) rows2207 rfl
theorem part2209 : shared.Region MenuPage.config 2209 2211 0 2498 := region_at (by decide) rows2209 rfl
theorem part2211 : shared.Region MenuPage.config 2211 2213 0 2498 := region_at (by decide) rows2211 rfl
theorem part2213 : shared.Region MenuPage.config 2213 2215 0 2498 := region_at (by decide) rows2213 rfl
theorem part2215 : shared.Region MenuPage.config 2215 2217 0 2498 := region_at (by decide) rows2215 rfl
theorem part2217 : shared.Region MenuPage.config 2217 2219 0 2498 := region_at (by decide) rows2217 rfl
theorem part2219 : shared.Region MenuPage.config 2219 2221 0 2498 := region_at (by decide) rows2219 rfl

theorem to2209 : shared.Region MenuPage.config 2205 2209 0 2498 := part2205.rows part2207
theorem to2211 : shared.Region MenuPage.config 2205 2211 0 2498 := to2209.rows part2209
theorem to2213 : shared.Region MenuPage.config 2205 2213 0 2498 := to2211.rows part2211
theorem to2215 : shared.Region MenuPage.config 2205 2215 0 2498 := to2213.rows part2213
theorem to2217 : shared.Region MenuPage.config 2205 2217 0 2498 := to2215.rows part2215
theorem to2219 : shared.Region MenuPage.config 2205 2219 0 2498 := to2217.rows part2217

/-- All rows of this module. -/
theorem region2205 : shared.Region MenuPage.config 2205 2221 0 2498 := to2219.rows part2219

end Domino.Motif.TreeChart
