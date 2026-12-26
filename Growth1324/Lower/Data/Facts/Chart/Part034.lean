module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 817 to 840 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows817 : rowsAt 817 3 = true := by decide +kernel
theorem rows820 : rowsAt 820 3 = true := by decide +kernel
theorem rows823 : rowsAt 823 3 = true := by decide +kernel
theorem rows826 : rowsAt 826 3 = true := by decide +kernel
theorem rows829 : rowsAt 829 3 = true := by decide +kernel
theorem rows832 : rowsAt 832 3 = true := by decide +kernel
theorem rows835 : rowsAt 835 3 = true := by decide +kernel
theorem rows838 : rowsAt 838 3 = true := by decide +kernel

theorem part817 : shared.Region MenuPage.config 817 820 0 2498 := region_at (by decide) rows817 rfl
theorem part820 : shared.Region MenuPage.config 820 823 0 2498 := region_at (by decide) rows820 rfl
theorem part823 : shared.Region MenuPage.config 823 826 0 2498 := region_at (by decide) rows823 rfl
theorem part826 : shared.Region MenuPage.config 826 829 0 2498 := region_at (by decide) rows826 rfl
theorem part829 : shared.Region MenuPage.config 829 832 0 2498 := region_at (by decide) rows829 rfl
theorem part832 : shared.Region MenuPage.config 832 835 0 2498 := region_at (by decide) rows832 rfl
theorem part835 : shared.Region MenuPage.config 835 838 0 2498 := region_at (by decide) rows835 rfl
theorem part838 : shared.Region MenuPage.config 838 841 0 2498 := region_at (by decide) rows838 rfl

theorem to823 : shared.Region MenuPage.config 817 823 0 2498 := part817.rows part820
theorem to826 : shared.Region MenuPage.config 817 826 0 2498 := to823.rows part823
theorem to829 : shared.Region MenuPage.config 817 829 0 2498 := to826.rows part826
theorem to832 : shared.Region MenuPage.config 817 832 0 2498 := to829.rows part829
theorem to835 : shared.Region MenuPage.config 817 835 0 2498 := to832.rows part832
theorem to838 : shared.Region MenuPage.config 817 838 0 2498 := to835.rows part835

/-- All rows of this module. -/
theorem region817 : shared.Region MenuPage.config 817 841 0 2498 := to838.rows part838

end Domino.Motif.TreeChart
