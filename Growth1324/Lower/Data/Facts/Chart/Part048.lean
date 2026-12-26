module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1069 to 1084 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1069 : rowsAt 1069 2 = true := by decide +kernel
theorem rows1071 : rowsAt 1071 2 = true := by decide +kernel
theorem rows1073 : rowsAt 1073 2 = true := by decide +kernel
theorem rows1075 : rowsAt 1075 2 = true := by decide +kernel
theorem rows1077 : rowsAt 1077 2 = true := by decide +kernel
theorem rows1079 : rowsAt 1079 2 = true := by decide +kernel
theorem rows1081 : rowsAt 1081 2 = true := by decide +kernel
theorem rows1083 : rowsAt 1083 2 = true := by decide +kernel

theorem part1069 : shared.Region MenuPage.config 1069 1071 0 2498 := region_at (by decide) rows1069 rfl
theorem part1071 : shared.Region MenuPage.config 1071 1073 0 2498 := region_at (by decide) rows1071 rfl
theorem part1073 : shared.Region MenuPage.config 1073 1075 0 2498 := region_at (by decide) rows1073 rfl
theorem part1075 : shared.Region MenuPage.config 1075 1077 0 2498 := region_at (by decide) rows1075 rfl
theorem part1077 : shared.Region MenuPage.config 1077 1079 0 2498 := region_at (by decide) rows1077 rfl
theorem part1079 : shared.Region MenuPage.config 1079 1081 0 2498 := region_at (by decide) rows1079 rfl
theorem part1081 : shared.Region MenuPage.config 1081 1083 0 2498 := region_at (by decide) rows1081 rfl
theorem part1083 : shared.Region MenuPage.config 1083 1085 0 2498 := region_at (by decide) rows1083 rfl

theorem to1073 : shared.Region MenuPage.config 1069 1073 0 2498 := part1069.rows part1071
theorem to1075 : shared.Region MenuPage.config 1069 1075 0 2498 := to1073.rows part1073
theorem to1077 : shared.Region MenuPage.config 1069 1077 0 2498 := to1075.rows part1075
theorem to1079 : shared.Region MenuPage.config 1069 1079 0 2498 := to1077.rows part1077
theorem to1081 : shared.Region MenuPage.config 1069 1081 0 2498 := to1079.rows part1079
theorem to1083 : shared.Region MenuPage.config 1069 1083 0 2498 := to1081.rows part1081

/-- All rows of this module. -/
theorem region1069 : shared.Region MenuPage.config 1069 1085 0 2498 := to1083.rows part1083

end Domino.Motif.TreeChart
