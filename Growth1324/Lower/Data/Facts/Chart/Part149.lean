module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2685 to 2700 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2685 : rowsAt 2685 2 = true := by decide +kernel
theorem rows2687 : rowsAt 2687 2 = true := by decide +kernel
theorem rows2689 : rowsAt 2689 2 = true := by decide +kernel
theorem rows2691 : rowsAt 2691 2 = true := by decide +kernel
theorem rows2693 : rowsAt 2693 2 = true := by decide +kernel
theorem rows2695 : rowsAt 2695 2 = true := by decide +kernel
theorem rows2697 : rowsAt 2697 2 = true := by decide +kernel
theorem rows2699 : rowsAt 2699 2 = true := by decide +kernel

theorem part2685 : shared.Region MenuPage.config 2685 2687 0 2498 := region_at (by decide) rows2685 rfl
theorem part2687 : shared.Region MenuPage.config 2687 2689 0 2498 := region_at (by decide) rows2687 rfl
theorem part2689 : shared.Region MenuPage.config 2689 2691 0 2498 := region_at (by decide) rows2689 rfl
theorem part2691 : shared.Region MenuPage.config 2691 2693 0 2498 := region_at (by decide) rows2691 rfl
theorem part2693 : shared.Region MenuPage.config 2693 2695 0 2498 := region_at (by decide) rows2693 rfl
theorem part2695 : shared.Region MenuPage.config 2695 2697 0 2498 := region_at (by decide) rows2695 rfl
theorem part2697 : shared.Region MenuPage.config 2697 2699 0 2498 := region_at (by decide) rows2697 rfl
theorem part2699 : shared.Region MenuPage.config 2699 2701 0 2498 := region_at (by decide) rows2699 rfl

theorem to2689 : shared.Region MenuPage.config 2685 2689 0 2498 := part2685.rows part2687
theorem to2691 : shared.Region MenuPage.config 2685 2691 0 2498 := to2689.rows part2689
theorem to2693 : shared.Region MenuPage.config 2685 2693 0 2498 := to2691.rows part2691
theorem to2695 : shared.Region MenuPage.config 2685 2695 0 2498 := to2693.rows part2693
theorem to2697 : shared.Region MenuPage.config 2685 2697 0 2498 := to2695.rows part2695
theorem to2699 : shared.Region MenuPage.config 2685 2699 0 2498 := to2697.rows part2697

/-- All rows of this module. -/
theorem region2685 : shared.Region MenuPage.config 2685 2701 0 2498 := to2699.rows part2699

end Domino.Motif.TreeChart
