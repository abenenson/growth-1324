module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 745 to 768 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows745 : rowsAt 745 3 = true := by decide +kernel
theorem rows748 : rowsAt 748 3 = true := by decide +kernel
theorem rows751 : rowsAt 751 3 = true := by decide +kernel
theorem rows754 : rowsAt 754 3 = true := by decide +kernel
theorem rows757 : rowsAt 757 3 = true := by decide +kernel
theorem rows760 : rowsAt 760 3 = true := by decide +kernel
theorem rows763 : rowsAt 763 3 = true := by decide +kernel
theorem rows766 : rowsAt 766 3 = true := by decide +kernel

theorem part745 : shared.Region MenuPage.config 745 748 0 2498 := region_at (by decide) rows745 rfl
theorem part748 : shared.Region MenuPage.config 748 751 0 2498 := region_at (by decide) rows748 rfl
theorem part751 : shared.Region MenuPage.config 751 754 0 2498 := region_at (by decide) rows751 rfl
theorem part754 : shared.Region MenuPage.config 754 757 0 2498 := region_at (by decide) rows754 rfl
theorem part757 : shared.Region MenuPage.config 757 760 0 2498 := region_at (by decide) rows757 rfl
theorem part760 : shared.Region MenuPage.config 760 763 0 2498 := region_at (by decide) rows760 rfl
theorem part763 : shared.Region MenuPage.config 763 766 0 2498 := region_at (by decide) rows763 rfl
theorem part766 : shared.Region MenuPage.config 766 769 0 2498 := region_at (by decide) rows766 rfl

theorem to751 : shared.Region MenuPage.config 745 751 0 2498 := part745.rows part748
theorem to754 : shared.Region MenuPage.config 745 754 0 2498 := to751.rows part751
theorem to757 : shared.Region MenuPage.config 745 757 0 2498 := to754.rows part754
theorem to760 : shared.Region MenuPage.config 745 760 0 2498 := to757.rows part757
theorem to763 : shared.Region MenuPage.config 745 763 0 2498 := to760.rows part760
theorem to766 : shared.Region MenuPage.config 745 766 0 2498 := to763.rows part763

/-- All rows of this module. -/
theorem region745 : shared.Region MenuPage.config 745 769 0 2498 := to766.rows part766

end Domino.Motif.TreeChart
