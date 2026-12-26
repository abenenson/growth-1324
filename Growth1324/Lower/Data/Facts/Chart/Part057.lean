module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1213 to 1228 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1213 : rowsAt 1213 2 = true := by decide +kernel
theorem rows1215 : rowsAt 1215 2 = true := by decide +kernel
theorem rows1217 : rowsAt 1217 2 = true := by decide +kernel
theorem rows1219 : rowsAt 1219 2 = true := by decide +kernel
theorem rows1221 : rowsAt 1221 2 = true := by decide +kernel
theorem rows1223 : rowsAt 1223 2 = true := by decide +kernel
theorem rows1225 : rowsAt 1225 2 = true := by decide +kernel
theorem rows1227 : rowsAt 1227 2 = true := by decide +kernel

theorem part1213 : shared.Region MenuPage.config 1213 1215 0 2498 := region_at (by decide) rows1213 rfl
theorem part1215 : shared.Region MenuPage.config 1215 1217 0 2498 := region_at (by decide) rows1215 rfl
theorem part1217 : shared.Region MenuPage.config 1217 1219 0 2498 := region_at (by decide) rows1217 rfl
theorem part1219 : shared.Region MenuPage.config 1219 1221 0 2498 := region_at (by decide) rows1219 rfl
theorem part1221 : shared.Region MenuPage.config 1221 1223 0 2498 := region_at (by decide) rows1221 rfl
theorem part1223 : shared.Region MenuPage.config 1223 1225 0 2498 := region_at (by decide) rows1223 rfl
theorem part1225 : shared.Region MenuPage.config 1225 1227 0 2498 := region_at (by decide) rows1225 rfl
theorem part1227 : shared.Region MenuPage.config 1227 1229 0 2498 := region_at (by decide) rows1227 rfl

theorem to1217 : shared.Region MenuPage.config 1213 1217 0 2498 := part1213.rows part1215
theorem to1219 : shared.Region MenuPage.config 1213 1219 0 2498 := to1217.rows part1217
theorem to1221 : shared.Region MenuPage.config 1213 1221 0 2498 := to1219.rows part1219
theorem to1223 : shared.Region MenuPage.config 1213 1223 0 2498 := to1221.rows part1221
theorem to1225 : shared.Region MenuPage.config 1213 1225 0 2498 := to1223.rows part1223
theorem to1227 : shared.Region MenuPage.config 1213 1227 0 2498 := to1225.rows part1225

/-- All rows of this module. -/
theorem region1213 : shared.Region MenuPage.config 1213 1229 0 2498 := to1227.rows part1227

end Domino.Motif.TreeChart
