module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2365 to 2380 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2365 : rowsAt 2365 2 = true := by decide +kernel
theorem rows2367 : rowsAt 2367 2 = true := by decide +kernel
theorem rows2369 : rowsAt 2369 2 = true := by decide +kernel
theorem rows2371 : rowsAt 2371 2 = true := by decide +kernel
theorem rows2373 : rowsAt 2373 2 = true := by decide +kernel
theorem rows2375 : rowsAt 2375 2 = true := by decide +kernel
theorem rows2377 : rowsAt 2377 2 = true := by decide +kernel
theorem rows2379 : rowsAt 2379 2 = true := by decide +kernel

theorem part2365 : shared.Region MenuPage.config 2365 2367 0 2498 := region_at (by decide) rows2365 rfl
theorem part2367 : shared.Region MenuPage.config 2367 2369 0 2498 := region_at (by decide) rows2367 rfl
theorem part2369 : shared.Region MenuPage.config 2369 2371 0 2498 := region_at (by decide) rows2369 rfl
theorem part2371 : shared.Region MenuPage.config 2371 2373 0 2498 := region_at (by decide) rows2371 rfl
theorem part2373 : shared.Region MenuPage.config 2373 2375 0 2498 := region_at (by decide) rows2373 rfl
theorem part2375 : shared.Region MenuPage.config 2375 2377 0 2498 := region_at (by decide) rows2375 rfl
theorem part2377 : shared.Region MenuPage.config 2377 2379 0 2498 := region_at (by decide) rows2377 rfl
theorem part2379 : shared.Region MenuPage.config 2379 2381 0 2498 := region_at (by decide) rows2379 rfl

theorem to2369 : shared.Region MenuPage.config 2365 2369 0 2498 := part2365.rows part2367
theorem to2371 : shared.Region MenuPage.config 2365 2371 0 2498 := to2369.rows part2369
theorem to2373 : shared.Region MenuPage.config 2365 2373 0 2498 := to2371.rows part2371
theorem to2375 : shared.Region MenuPage.config 2365 2375 0 2498 := to2373.rows part2373
theorem to2377 : shared.Region MenuPage.config 2365 2377 0 2498 := to2375.rows part2375
theorem to2379 : shared.Region MenuPage.config 2365 2379 0 2498 := to2377.rows part2377

/-- All rows of this module. -/
theorem region2365 : shared.Region MenuPage.config 2365 2381 0 2498 := to2379.rows part2379

end Domino.Motif.TreeChart
