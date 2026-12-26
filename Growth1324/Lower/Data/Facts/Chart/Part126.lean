module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2317 to 2332 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2317 : rowsAt 2317 2 = true := by decide +kernel
theorem rows2319 : rowsAt 2319 2 = true := by decide +kernel
theorem rows2321 : rowsAt 2321 2 = true := by decide +kernel
theorem rows2323 : rowsAt 2323 2 = true := by decide +kernel
theorem rows2325 : rowsAt 2325 2 = true := by decide +kernel
theorem rows2327 : rowsAt 2327 2 = true := by decide +kernel
theorem rows2329 : rowsAt 2329 2 = true := by decide +kernel
theorem rows2331 : rowsAt 2331 2 = true := by decide +kernel

theorem part2317 : shared.Region MenuPage.config 2317 2319 0 2498 := region_at (by decide) rows2317 rfl
theorem part2319 : shared.Region MenuPage.config 2319 2321 0 2498 := region_at (by decide) rows2319 rfl
theorem part2321 : shared.Region MenuPage.config 2321 2323 0 2498 := region_at (by decide) rows2321 rfl
theorem part2323 : shared.Region MenuPage.config 2323 2325 0 2498 := region_at (by decide) rows2323 rfl
theorem part2325 : shared.Region MenuPage.config 2325 2327 0 2498 := region_at (by decide) rows2325 rfl
theorem part2327 : shared.Region MenuPage.config 2327 2329 0 2498 := region_at (by decide) rows2327 rfl
theorem part2329 : shared.Region MenuPage.config 2329 2331 0 2498 := region_at (by decide) rows2329 rfl
theorem part2331 : shared.Region MenuPage.config 2331 2333 0 2498 := region_at (by decide) rows2331 rfl

theorem to2321 : shared.Region MenuPage.config 2317 2321 0 2498 := part2317.rows part2319
theorem to2323 : shared.Region MenuPage.config 2317 2323 0 2498 := to2321.rows part2321
theorem to2325 : shared.Region MenuPage.config 2317 2325 0 2498 := to2323.rows part2323
theorem to2327 : shared.Region MenuPage.config 2317 2327 0 2498 := to2325.rows part2325
theorem to2329 : shared.Region MenuPage.config 2317 2329 0 2498 := to2327.rows part2327
theorem to2331 : shared.Region MenuPage.config 2317 2331 0 2498 := to2329.rows part2329

/-- All rows of this module. -/
theorem region2317 : shared.Region MenuPage.config 2317 2333 0 2498 := to2331.rows part2331

end Domino.Motif.TreeChart
