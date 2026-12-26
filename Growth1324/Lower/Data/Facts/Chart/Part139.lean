module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2525 to 2540 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2525 : rowsAt 2525 2 = true := by decide +kernel
theorem rows2527 : rowsAt 2527 2 = true := by decide +kernel
theorem rows2529 : rowsAt 2529 2 = true := by decide +kernel
theorem rows2531 : rowsAt 2531 2 = true := by decide +kernel
theorem rows2533 : rowsAt 2533 2 = true := by decide +kernel
theorem rows2535 : rowsAt 2535 2 = true := by decide +kernel
theorem rows2537 : rowsAt 2537 2 = true := by decide +kernel
theorem rows2539 : rowsAt 2539 2 = true := by decide +kernel

theorem part2525 : shared.Region MenuPage.config 2525 2527 0 2498 := region_at (by decide) rows2525 rfl
theorem part2527 : shared.Region MenuPage.config 2527 2529 0 2498 := region_at (by decide) rows2527 rfl
theorem part2529 : shared.Region MenuPage.config 2529 2531 0 2498 := region_at (by decide) rows2529 rfl
theorem part2531 : shared.Region MenuPage.config 2531 2533 0 2498 := region_at (by decide) rows2531 rfl
theorem part2533 : shared.Region MenuPage.config 2533 2535 0 2498 := region_at (by decide) rows2533 rfl
theorem part2535 : shared.Region MenuPage.config 2535 2537 0 2498 := region_at (by decide) rows2535 rfl
theorem part2537 : shared.Region MenuPage.config 2537 2539 0 2498 := region_at (by decide) rows2537 rfl
theorem part2539 : shared.Region MenuPage.config 2539 2541 0 2498 := region_at (by decide) rows2539 rfl

theorem to2529 : shared.Region MenuPage.config 2525 2529 0 2498 := part2525.rows part2527
theorem to2531 : shared.Region MenuPage.config 2525 2531 0 2498 := to2529.rows part2529
theorem to2533 : shared.Region MenuPage.config 2525 2533 0 2498 := to2531.rows part2531
theorem to2535 : shared.Region MenuPage.config 2525 2535 0 2498 := to2533.rows part2533
theorem to2537 : shared.Region MenuPage.config 2525 2537 0 2498 := to2535.rows part2535
theorem to2539 : shared.Region MenuPage.config 2525 2539 0 2498 := to2537.rows part2537

/-- All rows of this module. -/
theorem region2525 : shared.Region MenuPage.config 2525 2541 0 2498 := to2539.rows part2539

end Domino.Motif.TreeChart
