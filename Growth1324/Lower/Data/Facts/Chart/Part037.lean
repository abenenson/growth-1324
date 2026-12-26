module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 889 to 908 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows889 : rowsAt 889 3 = true := by decide +kernel
theorem rows892 : rowsAt 892 3 = true := by decide +kernel
theorem rows895 : rowsAt 895 3 = true := by decide +kernel
theorem rows898 : rowsAt 898 3 = true := by decide +kernel
theorem rows901 : rowsAt 901 2 = true := by decide +kernel
theorem rows903 : rowsAt 903 2 = true := by decide +kernel
theorem rows905 : rowsAt 905 2 = true := by decide +kernel
theorem rows907 : rowsAt 907 2 = true := by decide +kernel

theorem part889 : shared.Region MenuPage.config 889 892 0 2498 := region_at (by decide) rows889 rfl
theorem part892 : shared.Region MenuPage.config 892 895 0 2498 := region_at (by decide) rows892 rfl
theorem part895 : shared.Region MenuPage.config 895 898 0 2498 := region_at (by decide) rows895 rfl
theorem part898 : shared.Region MenuPage.config 898 901 0 2498 := region_at (by decide) rows898 rfl
theorem part901 : shared.Region MenuPage.config 901 903 0 2498 := region_at (by decide) rows901 rfl
theorem part903 : shared.Region MenuPage.config 903 905 0 2498 := region_at (by decide) rows903 rfl
theorem part905 : shared.Region MenuPage.config 905 907 0 2498 := region_at (by decide) rows905 rfl
theorem part907 : shared.Region MenuPage.config 907 909 0 2498 := region_at (by decide) rows907 rfl

theorem to895 : shared.Region MenuPage.config 889 895 0 2498 := part889.rows part892
theorem to898 : shared.Region MenuPage.config 889 898 0 2498 := to895.rows part895
theorem to901 : shared.Region MenuPage.config 889 901 0 2498 := to898.rows part898
theorem to903 : shared.Region MenuPage.config 889 903 0 2498 := to901.rows part901
theorem to905 : shared.Region MenuPage.config 889 905 0 2498 := to903.rows part903
theorem to907 : shared.Region MenuPage.config 889 907 0 2498 := to905.rows part905

/-- All rows of this module. -/
theorem region889 : shared.Region MenuPage.config 889 909 0 2498 := to907.rows part907

end Domino.Motif.TreeChart
