module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 865 to 888 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows865 : rowsAt 865 3 = true := by decide +kernel
theorem rows868 : rowsAt 868 3 = true := by decide +kernel
theorem rows871 : rowsAt 871 3 = true := by decide +kernel
theorem rows874 : rowsAt 874 3 = true := by decide +kernel
theorem rows877 : rowsAt 877 3 = true := by decide +kernel
theorem rows880 : rowsAt 880 3 = true := by decide +kernel
theorem rows883 : rowsAt 883 3 = true := by decide +kernel
theorem rows886 : rowsAt 886 3 = true := by decide +kernel

theorem part865 : shared.Region MenuPage.config 865 868 0 2498 := region_at (by decide) rows865 rfl
theorem part868 : shared.Region MenuPage.config 868 871 0 2498 := region_at (by decide) rows868 rfl
theorem part871 : shared.Region MenuPage.config 871 874 0 2498 := region_at (by decide) rows871 rfl
theorem part874 : shared.Region MenuPage.config 874 877 0 2498 := region_at (by decide) rows874 rfl
theorem part877 : shared.Region MenuPage.config 877 880 0 2498 := region_at (by decide) rows877 rfl
theorem part880 : shared.Region MenuPage.config 880 883 0 2498 := region_at (by decide) rows880 rfl
theorem part883 : shared.Region MenuPage.config 883 886 0 2498 := region_at (by decide) rows883 rfl
theorem part886 : shared.Region MenuPage.config 886 889 0 2498 := region_at (by decide) rows886 rfl

theorem to871 : shared.Region MenuPage.config 865 871 0 2498 := part865.rows part868
theorem to874 : shared.Region MenuPage.config 865 874 0 2498 := to871.rows part871
theorem to877 : shared.Region MenuPage.config 865 877 0 2498 := to874.rows part874
theorem to880 : shared.Region MenuPage.config 865 880 0 2498 := to877.rows part877
theorem to883 : shared.Region MenuPage.config 865 883 0 2498 := to880.rows part880
theorem to886 : shared.Region MenuPage.config 865 886 0 2498 := to883.rows part883

/-- All rows of this module. -/
theorem region865 : shared.Region MenuPage.config 865 889 0 2498 := to886.rows part886

end Domino.Motif.TreeChart
