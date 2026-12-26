module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1197 to 1212 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1197 : rowsAt 1197 2 = true := by decide +kernel
theorem rows1199 : rowsAt 1199 2 = true := by decide +kernel
theorem rows1201 : rowsAt 1201 2 = true := by decide +kernel
theorem rows1203 : rowsAt 1203 2 = true := by decide +kernel
theorem rows1205 : rowsAt 1205 2 = true := by decide +kernel
theorem rows1207 : rowsAt 1207 2 = true := by decide +kernel
theorem rows1209 : rowsAt 1209 2 = true := by decide +kernel
theorem rows1211 : rowsAt 1211 2 = true := by decide +kernel

theorem part1197 : shared.Region MenuPage.config 1197 1199 0 2498 := region_at (by decide) rows1197 rfl
theorem part1199 : shared.Region MenuPage.config 1199 1201 0 2498 := region_at (by decide) rows1199 rfl
theorem part1201 : shared.Region MenuPage.config 1201 1203 0 2498 := region_at (by decide) rows1201 rfl
theorem part1203 : shared.Region MenuPage.config 1203 1205 0 2498 := region_at (by decide) rows1203 rfl
theorem part1205 : shared.Region MenuPage.config 1205 1207 0 2498 := region_at (by decide) rows1205 rfl
theorem part1207 : shared.Region MenuPage.config 1207 1209 0 2498 := region_at (by decide) rows1207 rfl
theorem part1209 : shared.Region MenuPage.config 1209 1211 0 2498 := region_at (by decide) rows1209 rfl
theorem part1211 : shared.Region MenuPage.config 1211 1213 0 2498 := region_at (by decide) rows1211 rfl

theorem to1201 : shared.Region MenuPage.config 1197 1201 0 2498 := part1197.rows part1199
theorem to1203 : shared.Region MenuPage.config 1197 1203 0 2498 := to1201.rows part1201
theorem to1205 : shared.Region MenuPage.config 1197 1205 0 2498 := to1203.rows part1203
theorem to1207 : shared.Region MenuPage.config 1197 1207 0 2498 := to1205.rows part1205
theorem to1209 : shared.Region MenuPage.config 1197 1209 0 2498 := to1207.rows part1207
theorem to1211 : shared.Region MenuPage.config 1197 1211 0 2498 := to1209.rows part1209

/-- All rows of this module. -/
theorem region1197 : shared.Region MenuPage.config 1197 1213 0 2498 := to1211.rows part1211

end Domino.Motif.TreeChart
