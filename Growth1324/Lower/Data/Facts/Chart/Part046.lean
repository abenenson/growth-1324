module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1037 to 1052 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1037 : rowsAt 1037 2 = true := by decide +kernel
theorem rows1039 : rowsAt 1039 2 = true := by decide +kernel
theorem rows1041 : rowsAt 1041 2 = true := by decide +kernel
theorem rows1043 : rowsAt 1043 2 = true := by decide +kernel
theorem rows1045 : rowsAt 1045 2 = true := by decide +kernel
theorem rows1047 : rowsAt 1047 2 = true := by decide +kernel
theorem rows1049 : rowsAt 1049 2 = true := by decide +kernel
theorem rows1051 : rowsAt 1051 2 = true := by decide +kernel

theorem part1037 : shared.Region MenuPage.config 1037 1039 0 2498 := region_at (by decide) rows1037 rfl
theorem part1039 : shared.Region MenuPage.config 1039 1041 0 2498 := region_at (by decide) rows1039 rfl
theorem part1041 : shared.Region MenuPage.config 1041 1043 0 2498 := region_at (by decide) rows1041 rfl
theorem part1043 : shared.Region MenuPage.config 1043 1045 0 2498 := region_at (by decide) rows1043 rfl
theorem part1045 : shared.Region MenuPage.config 1045 1047 0 2498 := region_at (by decide) rows1045 rfl
theorem part1047 : shared.Region MenuPage.config 1047 1049 0 2498 := region_at (by decide) rows1047 rfl
theorem part1049 : shared.Region MenuPage.config 1049 1051 0 2498 := region_at (by decide) rows1049 rfl
theorem part1051 : shared.Region MenuPage.config 1051 1053 0 2498 := region_at (by decide) rows1051 rfl

theorem to1041 : shared.Region MenuPage.config 1037 1041 0 2498 := part1037.rows part1039
theorem to1043 : shared.Region MenuPage.config 1037 1043 0 2498 := to1041.rows part1041
theorem to1045 : shared.Region MenuPage.config 1037 1045 0 2498 := to1043.rows part1043
theorem to1047 : shared.Region MenuPage.config 1037 1047 0 2498 := to1045.rows part1045
theorem to1049 : shared.Region MenuPage.config 1037 1049 0 2498 := to1047.rows part1047
theorem to1051 : shared.Region MenuPage.config 1037 1051 0 2498 := to1049.rows part1049

/-- All rows of this module. -/
theorem region1037 : shared.Region MenuPage.config 1037 1053 0 2498 := to1051.rows part1051

end Domino.Motif.TreeChart
