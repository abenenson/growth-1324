module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2541 to 2556 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2541 : rowsAt 2541 2 = true := by decide +kernel
theorem rows2543 : rowsAt 2543 2 = true := by decide +kernel
theorem rows2545 : rowsAt 2545 2 = true := by decide +kernel
theorem rows2547 : rowsAt 2547 2 = true := by decide +kernel
theorem rows2549 : rowsAt 2549 2 = true := by decide +kernel
theorem rows2551 : rowsAt 2551 2 = true := by decide +kernel
theorem rows2553 : rowsAt 2553 2 = true := by decide +kernel
theorem rows2555 : rowsAt 2555 2 = true := by decide +kernel

theorem part2541 : shared.Region MenuPage.config 2541 2543 0 2498 := region_at (by decide) rows2541 rfl
theorem part2543 : shared.Region MenuPage.config 2543 2545 0 2498 := region_at (by decide) rows2543 rfl
theorem part2545 : shared.Region MenuPage.config 2545 2547 0 2498 := region_at (by decide) rows2545 rfl
theorem part2547 : shared.Region MenuPage.config 2547 2549 0 2498 := region_at (by decide) rows2547 rfl
theorem part2549 : shared.Region MenuPage.config 2549 2551 0 2498 := region_at (by decide) rows2549 rfl
theorem part2551 : shared.Region MenuPage.config 2551 2553 0 2498 := region_at (by decide) rows2551 rfl
theorem part2553 : shared.Region MenuPage.config 2553 2555 0 2498 := region_at (by decide) rows2553 rfl
theorem part2555 : shared.Region MenuPage.config 2555 2557 0 2498 := region_at (by decide) rows2555 rfl

theorem to2545 : shared.Region MenuPage.config 2541 2545 0 2498 := part2541.rows part2543
theorem to2547 : shared.Region MenuPage.config 2541 2547 0 2498 := to2545.rows part2545
theorem to2549 : shared.Region MenuPage.config 2541 2549 0 2498 := to2547.rows part2547
theorem to2551 : shared.Region MenuPage.config 2541 2551 0 2498 := to2549.rows part2549
theorem to2553 : shared.Region MenuPage.config 2541 2553 0 2498 := to2551.rows part2551
theorem to2555 : shared.Region MenuPage.config 2541 2555 0 2498 := to2553.rows part2553

/-- All rows of this module. -/
theorem region2541 : shared.Region MenuPage.config 2541 2557 0 2498 := to2555.rows part2555

end Domino.Motif.TreeChart
