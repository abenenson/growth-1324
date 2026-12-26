module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2333 to 2348 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2333 : rowsAt 2333 2 = true := by decide +kernel
theorem rows2335 : rowsAt 2335 2 = true := by decide +kernel
theorem rows2337 : rowsAt 2337 2 = true := by decide +kernel
theorem rows2339 : rowsAt 2339 2 = true := by decide +kernel
theorem rows2341 : rowsAt 2341 2 = true := by decide +kernel
theorem rows2343 : rowsAt 2343 2 = true := by decide +kernel
theorem rows2345 : rowsAt 2345 2 = true := by decide +kernel
theorem rows2347 : rowsAt 2347 2 = true := by decide +kernel

theorem part2333 : shared.Region MenuPage.config 2333 2335 0 2498 := region_at (by decide) rows2333 rfl
theorem part2335 : shared.Region MenuPage.config 2335 2337 0 2498 := region_at (by decide) rows2335 rfl
theorem part2337 : shared.Region MenuPage.config 2337 2339 0 2498 := region_at (by decide) rows2337 rfl
theorem part2339 : shared.Region MenuPage.config 2339 2341 0 2498 := region_at (by decide) rows2339 rfl
theorem part2341 : shared.Region MenuPage.config 2341 2343 0 2498 := region_at (by decide) rows2341 rfl
theorem part2343 : shared.Region MenuPage.config 2343 2345 0 2498 := region_at (by decide) rows2343 rfl
theorem part2345 : shared.Region MenuPage.config 2345 2347 0 2498 := region_at (by decide) rows2345 rfl
theorem part2347 : shared.Region MenuPage.config 2347 2349 0 2498 := region_at (by decide) rows2347 rfl

theorem to2337 : shared.Region MenuPage.config 2333 2337 0 2498 := part2333.rows part2335
theorem to2339 : shared.Region MenuPage.config 2333 2339 0 2498 := to2337.rows part2337
theorem to2341 : shared.Region MenuPage.config 2333 2341 0 2498 := to2339.rows part2339
theorem to2343 : shared.Region MenuPage.config 2333 2343 0 2498 := to2341.rows part2341
theorem to2345 : shared.Region MenuPage.config 2333 2345 0 2498 := to2343.rows part2343
theorem to2347 : shared.Region MenuPage.config 2333 2347 0 2498 := to2345.rows part2345

/-- All rows of this module. -/
theorem region2333 : shared.Region MenuPage.config 2333 2349 0 2498 := to2347.rows part2347

end Domino.Motif.TreeChart
