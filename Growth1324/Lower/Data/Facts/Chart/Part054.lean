module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1165 to 1180 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1165 : rowsAt 1165 2 = true := by decide +kernel
theorem rows1167 : rowsAt 1167 2 = true := by decide +kernel
theorem rows1169 : rowsAt 1169 2 = true := by decide +kernel
theorem rows1171 : rowsAt 1171 2 = true := by decide +kernel
theorem rows1173 : rowsAt 1173 2 = true := by decide +kernel
theorem rows1175 : rowsAt 1175 2 = true := by decide +kernel
theorem rows1177 : rowsAt 1177 2 = true := by decide +kernel
theorem rows1179 : rowsAt 1179 2 = true := by decide +kernel

theorem part1165 : shared.Region MenuPage.config 1165 1167 0 2498 := region_at (by decide) rows1165 rfl
theorem part1167 : shared.Region MenuPage.config 1167 1169 0 2498 := region_at (by decide) rows1167 rfl
theorem part1169 : shared.Region MenuPage.config 1169 1171 0 2498 := region_at (by decide) rows1169 rfl
theorem part1171 : shared.Region MenuPage.config 1171 1173 0 2498 := region_at (by decide) rows1171 rfl
theorem part1173 : shared.Region MenuPage.config 1173 1175 0 2498 := region_at (by decide) rows1173 rfl
theorem part1175 : shared.Region MenuPage.config 1175 1177 0 2498 := region_at (by decide) rows1175 rfl
theorem part1177 : shared.Region MenuPage.config 1177 1179 0 2498 := region_at (by decide) rows1177 rfl
theorem part1179 : shared.Region MenuPage.config 1179 1181 0 2498 := region_at (by decide) rows1179 rfl

theorem to1169 : shared.Region MenuPage.config 1165 1169 0 2498 := part1165.rows part1167
theorem to1171 : shared.Region MenuPage.config 1165 1171 0 2498 := to1169.rows part1169
theorem to1173 : shared.Region MenuPage.config 1165 1173 0 2498 := to1171.rows part1171
theorem to1175 : shared.Region MenuPage.config 1165 1175 0 2498 := to1173.rows part1173
theorem to1177 : shared.Region MenuPage.config 1165 1177 0 2498 := to1175.rows part1175
theorem to1179 : shared.Region MenuPage.config 1165 1179 0 2498 := to1177.rows part1177

/-- All rows of this module. -/
theorem region1165 : shared.Region MenuPage.config 1165 1181 0 2498 := to1179.rows part1179

end Domino.Motif.TreeChart
