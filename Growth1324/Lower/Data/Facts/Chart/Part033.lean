module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 793 to 816 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows793 : rowsAt 793 3 = true := by decide +kernel
theorem rows796 : rowsAt 796 3 = true := by decide +kernel
theorem rows799 : rowsAt 799 3 = true := by decide +kernel
theorem rows802 : rowsAt 802 3 = true := by decide +kernel
theorem rows805 : rowsAt 805 3 = true := by decide +kernel
theorem rows808 : rowsAt 808 3 = true := by decide +kernel
theorem rows811 : rowsAt 811 3 = true := by decide +kernel
theorem rows814 : rowsAt 814 3 = true := by decide +kernel

theorem part793 : shared.Region MenuPage.config 793 796 0 2498 := region_at (by decide) rows793 rfl
theorem part796 : shared.Region MenuPage.config 796 799 0 2498 := region_at (by decide) rows796 rfl
theorem part799 : shared.Region MenuPage.config 799 802 0 2498 := region_at (by decide) rows799 rfl
theorem part802 : shared.Region MenuPage.config 802 805 0 2498 := region_at (by decide) rows802 rfl
theorem part805 : shared.Region MenuPage.config 805 808 0 2498 := region_at (by decide) rows805 rfl
theorem part808 : shared.Region MenuPage.config 808 811 0 2498 := region_at (by decide) rows808 rfl
theorem part811 : shared.Region MenuPage.config 811 814 0 2498 := region_at (by decide) rows811 rfl
theorem part814 : shared.Region MenuPage.config 814 817 0 2498 := region_at (by decide) rows814 rfl

theorem to799 : shared.Region MenuPage.config 793 799 0 2498 := part793.rows part796
theorem to802 : shared.Region MenuPage.config 793 802 0 2498 := to799.rows part799
theorem to805 : shared.Region MenuPage.config 793 805 0 2498 := to802.rows part802
theorem to808 : shared.Region MenuPage.config 793 808 0 2498 := to805.rows part805
theorem to811 : shared.Region MenuPage.config 793 811 0 2498 := to808.rows part808
theorem to814 : shared.Region MenuPage.config 793 814 0 2498 := to811.rows part811

/-- All rows of this module. -/
theorem region793 : shared.Region MenuPage.config 793 817 0 2498 := to814.rows part814

end Domino.Motif.TreeChart
