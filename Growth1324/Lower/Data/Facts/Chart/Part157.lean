module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2813 to 2828 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2813 : rowsAt 2813 2 = true := by decide +kernel
theorem rows2815 : rowsAt 2815 2 = true := by decide +kernel
theorem rows2817 : rowsAt 2817 2 = true := by decide +kernel
theorem rows2819 : rowsAt 2819 2 = true := by decide +kernel
theorem rows2821 : rowsAt 2821 2 = true := by decide +kernel
theorem rows2823 : rowsAt 2823 2 = true := by decide +kernel
theorem rows2825 : rowsAt 2825 2 = true := by decide +kernel
theorem rows2827 : rowsAt 2827 2 = true := by decide +kernel

theorem part2813 : shared.Region MenuPage.config 2813 2815 0 2498 := region_at (by decide) rows2813 rfl
theorem part2815 : shared.Region MenuPage.config 2815 2817 0 2498 := region_at (by decide) rows2815 rfl
theorem part2817 : shared.Region MenuPage.config 2817 2819 0 2498 := region_at (by decide) rows2817 rfl
theorem part2819 : shared.Region MenuPage.config 2819 2821 0 2498 := region_at (by decide) rows2819 rfl
theorem part2821 : shared.Region MenuPage.config 2821 2823 0 2498 := region_at (by decide) rows2821 rfl
theorem part2823 : shared.Region MenuPage.config 2823 2825 0 2498 := region_at (by decide) rows2823 rfl
theorem part2825 : shared.Region MenuPage.config 2825 2827 0 2498 := region_at (by decide) rows2825 rfl
theorem part2827 : shared.Region MenuPage.config 2827 2829 0 2498 := region_at (by decide) rows2827 rfl

theorem to2817 : shared.Region MenuPage.config 2813 2817 0 2498 := part2813.rows part2815
theorem to2819 : shared.Region MenuPage.config 2813 2819 0 2498 := to2817.rows part2817
theorem to2821 : shared.Region MenuPage.config 2813 2821 0 2498 := to2819.rows part2819
theorem to2823 : shared.Region MenuPage.config 2813 2823 0 2498 := to2821.rows part2821
theorem to2825 : shared.Region MenuPage.config 2813 2825 0 2498 := to2823.rows part2823
theorem to2827 : shared.Region MenuPage.config 2813 2827 0 2498 := to2825.rows part2825

/-- All rows of this module. -/
theorem region2813 : shared.Region MenuPage.config 2813 2829 0 2498 := to2827.rows part2827

end Domino.Motif.TreeChart
