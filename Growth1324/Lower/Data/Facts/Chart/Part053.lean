module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1149 to 1164 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1149 : rowsAt 1149 2 = true := by decide +kernel
theorem rows1151 : rowsAt 1151 2 = true := by decide +kernel
theorem rows1153 : rowsAt 1153 2 = true := by decide +kernel
theorem rows1155 : rowsAt 1155 2 = true := by decide +kernel
theorem rows1157 : rowsAt 1157 2 = true := by decide +kernel
theorem rows1159 : rowsAt 1159 2 = true := by decide +kernel
theorem rows1161 : rowsAt 1161 2 = true := by decide +kernel
theorem rows1163 : rowsAt 1163 2 = true := by decide +kernel

theorem part1149 : shared.Region MenuPage.config 1149 1151 0 2498 := region_at (by decide) rows1149 rfl
theorem part1151 : shared.Region MenuPage.config 1151 1153 0 2498 := region_at (by decide) rows1151 rfl
theorem part1153 : shared.Region MenuPage.config 1153 1155 0 2498 := region_at (by decide) rows1153 rfl
theorem part1155 : shared.Region MenuPage.config 1155 1157 0 2498 := region_at (by decide) rows1155 rfl
theorem part1157 : shared.Region MenuPage.config 1157 1159 0 2498 := region_at (by decide) rows1157 rfl
theorem part1159 : shared.Region MenuPage.config 1159 1161 0 2498 := region_at (by decide) rows1159 rfl
theorem part1161 : shared.Region MenuPage.config 1161 1163 0 2498 := region_at (by decide) rows1161 rfl
theorem part1163 : shared.Region MenuPage.config 1163 1165 0 2498 := region_at (by decide) rows1163 rfl

theorem to1153 : shared.Region MenuPage.config 1149 1153 0 2498 := part1149.rows part1151
theorem to1155 : shared.Region MenuPage.config 1149 1155 0 2498 := to1153.rows part1153
theorem to1157 : shared.Region MenuPage.config 1149 1157 0 2498 := to1155.rows part1155
theorem to1159 : shared.Region MenuPage.config 1149 1159 0 2498 := to1157.rows part1157
theorem to1161 : shared.Region MenuPage.config 1149 1161 0 2498 := to1159.rows part1159
theorem to1163 : shared.Region MenuPage.config 1149 1163 0 2498 := to1161.rows part1161

/-- All rows of this module. -/
theorem region1149 : shared.Region MenuPage.config 1149 1165 0 2498 := to1163.rows part1163

end Domino.Motif.TreeChart
