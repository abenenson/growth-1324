module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2573 to 2588 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2573 : rowsAt 2573 2 = true := by decide +kernel
theorem rows2575 : rowsAt 2575 2 = true := by decide +kernel
theorem rows2577 : rowsAt 2577 2 = true := by decide +kernel
theorem rows2579 : rowsAt 2579 2 = true := by decide +kernel
theorem rows2581 : rowsAt 2581 2 = true := by decide +kernel
theorem rows2583 : rowsAt 2583 2 = true := by decide +kernel
theorem rows2585 : rowsAt 2585 2 = true := by decide +kernel
theorem rows2587 : rowsAt 2587 2 = true := by decide +kernel

theorem part2573 : shared.Region MenuPage.config 2573 2575 0 2498 := region_at (by decide) rows2573 rfl
theorem part2575 : shared.Region MenuPage.config 2575 2577 0 2498 := region_at (by decide) rows2575 rfl
theorem part2577 : shared.Region MenuPage.config 2577 2579 0 2498 := region_at (by decide) rows2577 rfl
theorem part2579 : shared.Region MenuPage.config 2579 2581 0 2498 := region_at (by decide) rows2579 rfl
theorem part2581 : shared.Region MenuPage.config 2581 2583 0 2498 := region_at (by decide) rows2581 rfl
theorem part2583 : shared.Region MenuPage.config 2583 2585 0 2498 := region_at (by decide) rows2583 rfl
theorem part2585 : shared.Region MenuPage.config 2585 2587 0 2498 := region_at (by decide) rows2585 rfl
theorem part2587 : shared.Region MenuPage.config 2587 2589 0 2498 := region_at (by decide) rows2587 rfl

theorem to2577 : shared.Region MenuPage.config 2573 2577 0 2498 := part2573.rows part2575
theorem to2579 : shared.Region MenuPage.config 2573 2579 0 2498 := to2577.rows part2577
theorem to2581 : shared.Region MenuPage.config 2573 2581 0 2498 := to2579.rows part2579
theorem to2583 : shared.Region MenuPage.config 2573 2583 0 2498 := to2581.rows part2581
theorem to2585 : shared.Region MenuPage.config 2573 2585 0 2498 := to2583.rows part2583
theorem to2587 : shared.Region MenuPage.config 2573 2587 0 2498 := to2585.rows part2585

/-- All rows of this module. -/
theorem region2573 : shared.Region MenuPage.config 2573 2589 0 2498 := to2587.rows part2587

end Domino.Motif.TreeChart
