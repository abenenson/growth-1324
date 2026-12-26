module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2637 to 2652 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2637 : rowsAt 2637 2 = true := by decide +kernel
theorem rows2639 : rowsAt 2639 2 = true := by decide +kernel
theorem rows2641 : rowsAt 2641 2 = true := by decide +kernel
theorem rows2643 : rowsAt 2643 2 = true := by decide +kernel
theorem rows2645 : rowsAt 2645 2 = true := by decide +kernel
theorem rows2647 : rowsAt 2647 2 = true := by decide +kernel
theorem rows2649 : rowsAt 2649 2 = true := by decide +kernel
theorem rows2651 : rowsAt 2651 2 = true := by decide +kernel

theorem part2637 : shared.Region MenuPage.config 2637 2639 0 2498 := region_at (by decide) rows2637 rfl
theorem part2639 : shared.Region MenuPage.config 2639 2641 0 2498 := region_at (by decide) rows2639 rfl
theorem part2641 : shared.Region MenuPage.config 2641 2643 0 2498 := region_at (by decide) rows2641 rfl
theorem part2643 : shared.Region MenuPage.config 2643 2645 0 2498 := region_at (by decide) rows2643 rfl
theorem part2645 : shared.Region MenuPage.config 2645 2647 0 2498 := region_at (by decide) rows2645 rfl
theorem part2647 : shared.Region MenuPage.config 2647 2649 0 2498 := region_at (by decide) rows2647 rfl
theorem part2649 : shared.Region MenuPage.config 2649 2651 0 2498 := region_at (by decide) rows2649 rfl
theorem part2651 : shared.Region MenuPage.config 2651 2653 0 2498 := region_at (by decide) rows2651 rfl

theorem to2641 : shared.Region MenuPage.config 2637 2641 0 2498 := part2637.rows part2639
theorem to2643 : shared.Region MenuPage.config 2637 2643 0 2498 := to2641.rows part2641
theorem to2645 : shared.Region MenuPage.config 2637 2645 0 2498 := to2643.rows part2643
theorem to2647 : shared.Region MenuPage.config 2637 2647 0 2498 := to2645.rows part2645
theorem to2649 : shared.Region MenuPage.config 2637 2649 0 2498 := to2647.rows part2647
theorem to2651 : shared.Region MenuPage.config 2637 2651 0 2498 := to2649.rows part2649

/-- All rows of this module. -/
theorem region2637 : shared.Region MenuPage.config 2637 2653 0 2498 := to2651.rows part2651

end Domino.Motif.TreeChart
