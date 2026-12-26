module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2733 to 2748 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2733 : rowsAt 2733 2 = true := by decide +kernel
theorem rows2735 : rowsAt 2735 2 = true := by decide +kernel
theorem rows2737 : rowsAt 2737 2 = true := by decide +kernel
theorem rows2739 : rowsAt 2739 2 = true := by decide +kernel
theorem rows2741 : rowsAt 2741 2 = true := by decide +kernel
theorem rows2743 : rowsAt 2743 2 = true := by decide +kernel
theorem rows2745 : rowsAt 2745 2 = true := by decide +kernel
theorem rows2747 : rowsAt 2747 2 = true := by decide +kernel

theorem part2733 : shared.Region MenuPage.config 2733 2735 0 2498 := region_at (by decide) rows2733 rfl
theorem part2735 : shared.Region MenuPage.config 2735 2737 0 2498 := region_at (by decide) rows2735 rfl
theorem part2737 : shared.Region MenuPage.config 2737 2739 0 2498 := region_at (by decide) rows2737 rfl
theorem part2739 : shared.Region MenuPage.config 2739 2741 0 2498 := region_at (by decide) rows2739 rfl
theorem part2741 : shared.Region MenuPage.config 2741 2743 0 2498 := region_at (by decide) rows2741 rfl
theorem part2743 : shared.Region MenuPage.config 2743 2745 0 2498 := region_at (by decide) rows2743 rfl
theorem part2745 : shared.Region MenuPage.config 2745 2747 0 2498 := region_at (by decide) rows2745 rfl
theorem part2747 : shared.Region MenuPage.config 2747 2749 0 2498 := region_at (by decide) rows2747 rfl

theorem to2737 : shared.Region MenuPage.config 2733 2737 0 2498 := part2733.rows part2735
theorem to2739 : shared.Region MenuPage.config 2733 2739 0 2498 := to2737.rows part2737
theorem to2741 : shared.Region MenuPage.config 2733 2741 0 2498 := to2739.rows part2739
theorem to2743 : shared.Region MenuPage.config 2733 2743 0 2498 := to2741.rows part2741
theorem to2745 : shared.Region MenuPage.config 2733 2745 0 2498 := to2743.rows part2743
theorem to2747 : shared.Region MenuPage.config 2733 2747 0 2498 := to2745.rows part2745

/-- All rows of this module. -/
theorem region2733 : shared.Region MenuPage.config 2733 2749 0 2498 := to2747.rows part2747

end Domino.Motif.TreeChart
