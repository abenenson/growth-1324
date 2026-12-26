module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2765 to 2780 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2765 : rowsAt 2765 2 = true := by decide +kernel
theorem rows2767 : rowsAt 2767 2 = true := by decide +kernel
theorem rows2769 : rowsAt 2769 2 = true := by decide +kernel
theorem rows2771 : rowsAt 2771 2 = true := by decide +kernel
theorem rows2773 : rowsAt 2773 2 = true := by decide +kernel
theorem rows2775 : rowsAt 2775 2 = true := by decide +kernel
theorem rows2777 : rowsAt 2777 2 = true := by decide +kernel
theorem rows2779 : rowsAt 2779 2 = true := by decide +kernel

theorem part2765 : shared.Region MenuPage.config 2765 2767 0 2498 := region_at (by decide) rows2765 rfl
theorem part2767 : shared.Region MenuPage.config 2767 2769 0 2498 := region_at (by decide) rows2767 rfl
theorem part2769 : shared.Region MenuPage.config 2769 2771 0 2498 := region_at (by decide) rows2769 rfl
theorem part2771 : shared.Region MenuPage.config 2771 2773 0 2498 := region_at (by decide) rows2771 rfl
theorem part2773 : shared.Region MenuPage.config 2773 2775 0 2498 := region_at (by decide) rows2773 rfl
theorem part2775 : shared.Region MenuPage.config 2775 2777 0 2498 := region_at (by decide) rows2775 rfl
theorem part2777 : shared.Region MenuPage.config 2777 2779 0 2498 := region_at (by decide) rows2777 rfl
theorem part2779 : shared.Region MenuPage.config 2779 2781 0 2498 := region_at (by decide) rows2779 rfl

theorem to2769 : shared.Region MenuPage.config 2765 2769 0 2498 := part2765.rows part2767
theorem to2771 : shared.Region MenuPage.config 2765 2771 0 2498 := to2769.rows part2769
theorem to2773 : shared.Region MenuPage.config 2765 2773 0 2498 := to2771.rows part2771
theorem to2775 : shared.Region MenuPage.config 2765 2775 0 2498 := to2773.rows part2773
theorem to2777 : shared.Region MenuPage.config 2765 2777 0 2498 := to2775.rows part2775
theorem to2779 : shared.Region MenuPage.config 2765 2779 0 2498 := to2777.rows part2777

/-- All rows of this module. -/
theorem region2765 : shared.Region MenuPage.config 2765 2781 0 2498 := to2779.rows part2779

end Domino.Motif.TreeChart
