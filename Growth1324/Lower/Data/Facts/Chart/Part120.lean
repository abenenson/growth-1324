module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2221 to 2236 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2221 : rowsAt 2221 2 = true := by decide +kernel
theorem rows2223 : rowsAt 2223 2 = true := by decide +kernel
theorem rows2225 : rowsAt 2225 2 = true := by decide +kernel
theorem rows2227 : rowsAt 2227 2 = true := by decide +kernel
theorem rows2229 : rowsAt 2229 2 = true := by decide +kernel
theorem rows2231 : rowsAt 2231 2 = true := by decide +kernel
theorem rows2233 : rowsAt 2233 2 = true := by decide +kernel
theorem rows2235 : rowsAt 2235 2 = true := by decide +kernel

theorem part2221 : shared.Region MenuPage.config 2221 2223 0 2498 := region_at (by decide) rows2221 rfl
theorem part2223 : shared.Region MenuPage.config 2223 2225 0 2498 := region_at (by decide) rows2223 rfl
theorem part2225 : shared.Region MenuPage.config 2225 2227 0 2498 := region_at (by decide) rows2225 rfl
theorem part2227 : shared.Region MenuPage.config 2227 2229 0 2498 := region_at (by decide) rows2227 rfl
theorem part2229 : shared.Region MenuPage.config 2229 2231 0 2498 := region_at (by decide) rows2229 rfl
theorem part2231 : shared.Region MenuPage.config 2231 2233 0 2498 := region_at (by decide) rows2231 rfl
theorem part2233 : shared.Region MenuPage.config 2233 2235 0 2498 := region_at (by decide) rows2233 rfl
theorem part2235 : shared.Region MenuPage.config 2235 2237 0 2498 := region_at (by decide) rows2235 rfl

theorem to2225 : shared.Region MenuPage.config 2221 2225 0 2498 := part2221.rows part2223
theorem to2227 : shared.Region MenuPage.config 2221 2227 0 2498 := to2225.rows part2225
theorem to2229 : shared.Region MenuPage.config 2221 2229 0 2498 := to2227.rows part2227
theorem to2231 : shared.Region MenuPage.config 2221 2231 0 2498 := to2229.rows part2229
theorem to2233 : shared.Region MenuPage.config 2221 2233 0 2498 := to2231.rows part2231
theorem to2235 : shared.Region MenuPage.config 2221 2235 0 2498 := to2233.rows part2233

/-- All rows of this module. -/
theorem region2221 : shared.Region MenuPage.config 2221 2237 0 2498 := to2235.rows part2235

end Domino.Motif.TreeChart
