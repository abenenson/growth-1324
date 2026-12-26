module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2749 to 2764 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2749 : rowsAt 2749 2 = true := by decide +kernel
theorem rows2751 : rowsAt 2751 2 = true := by decide +kernel
theorem rows2753 : rowsAt 2753 2 = true := by decide +kernel
theorem rows2755 : rowsAt 2755 2 = true := by decide +kernel
theorem rows2757 : rowsAt 2757 2 = true := by decide +kernel
theorem rows2759 : rowsAt 2759 2 = true := by decide +kernel
theorem rows2761 : rowsAt 2761 2 = true := by decide +kernel
theorem rows2763 : rowsAt 2763 2 = true := by decide +kernel

theorem part2749 : shared.Region MenuPage.config 2749 2751 0 2498 := region_at (by decide) rows2749 rfl
theorem part2751 : shared.Region MenuPage.config 2751 2753 0 2498 := region_at (by decide) rows2751 rfl
theorem part2753 : shared.Region MenuPage.config 2753 2755 0 2498 := region_at (by decide) rows2753 rfl
theorem part2755 : shared.Region MenuPage.config 2755 2757 0 2498 := region_at (by decide) rows2755 rfl
theorem part2757 : shared.Region MenuPage.config 2757 2759 0 2498 := region_at (by decide) rows2757 rfl
theorem part2759 : shared.Region MenuPage.config 2759 2761 0 2498 := region_at (by decide) rows2759 rfl
theorem part2761 : shared.Region MenuPage.config 2761 2763 0 2498 := region_at (by decide) rows2761 rfl
theorem part2763 : shared.Region MenuPage.config 2763 2765 0 2498 := region_at (by decide) rows2763 rfl

theorem to2753 : shared.Region MenuPage.config 2749 2753 0 2498 := part2749.rows part2751
theorem to2755 : shared.Region MenuPage.config 2749 2755 0 2498 := to2753.rows part2753
theorem to2757 : shared.Region MenuPage.config 2749 2757 0 2498 := to2755.rows part2755
theorem to2759 : shared.Region MenuPage.config 2749 2759 0 2498 := to2757.rows part2757
theorem to2761 : shared.Region MenuPage.config 2749 2761 0 2498 := to2759.rows part2759
theorem to2763 : shared.Region MenuPage.config 2749 2763 0 2498 := to2761.rows part2761

/-- All rows of this module. -/
theorem region2749 : shared.Region MenuPage.config 2749 2765 0 2498 := to2763.rows part2763

end Domino.Motif.TreeChart
