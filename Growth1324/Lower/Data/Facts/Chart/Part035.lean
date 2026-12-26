module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 841 to 864 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows841 : rowsAt 841 3 = true := by decide +kernel
theorem rows844 : rowsAt 844 3 = true := by decide +kernel
theorem rows847 : rowsAt 847 3 = true := by decide +kernel
theorem rows850 : rowsAt 850 3 = true := by decide +kernel
theorem rows853 : rowsAt 853 3 = true := by decide +kernel
theorem rows856 : rowsAt 856 3 = true := by decide +kernel
theorem rows859 : rowsAt 859 3 = true := by decide +kernel
theorem rows862 : rowsAt 862 3 = true := by decide +kernel

theorem part841 : shared.Region MenuPage.config 841 844 0 2498 := region_at (by decide) rows841 rfl
theorem part844 : shared.Region MenuPage.config 844 847 0 2498 := region_at (by decide) rows844 rfl
theorem part847 : shared.Region MenuPage.config 847 850 0 2498 := region_at (by decide) rows847 rfl
theorem part850 : shared.Region MenuPage.config 850 853 0 2498 := region_at (by decide) rows850 rfl
theorem part853 : shared.Region MenuPage.config 853 856 0 2498 := region_at (by decide) rows853 rfl
theorem part856 : shared.Region MenuPage.config 856 859 0 2498 := region_at (by decide) rows856 rfl
theorem part859 : shared.Region MenuPage.config 859 862 0 2498 := region_at (by decide) rows859 rfl
theorem part862 : shared.Region MenuPage.config 862 865 0 2498 := region_at (by decide) rows862 rfl

theorem to847 : shared.Region MenuPage.config 841 847 0 2498 := part841.rows part844
theorem to850 : shared.Region MenuPage.config 841 850 0 2498 := to847.rows part847
theorem to853 : shared.Region MenuPage.config 841 853 0 2498 := to850.rows part850
theorem to856 : shared.Region MenuPage.config 841 856 0 2498 := to853.rows part853
theorem to859 : shared.Region MenuPage.config 841 859 0 2498 := to856.rows part856
theorem to862 : shared.Region MenuPage.config 841 862 0 2498 := to859.rows part859

/-- All rows of this module. -/
theorem region841 : shared.Region MenuPage.config 841 865 0 2498 := to862.rows part862

end Domino.Motif.TreeChart
