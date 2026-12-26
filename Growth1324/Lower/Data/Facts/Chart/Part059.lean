module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1245 to 1260 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1245 : rowsAt 1245 2 = true := by decide +kernel
theorem rows1247 : rowsAt 1247 2 = true := by decide +kernel
theorem rows1249 : rowsAt 1249 2 = true := by decide +kernel
theorem rows1251 : rowsAt 1251 2 = true := by decide +kernel
theorem rows1253 : rowsAt 1253 2 = true := by decide +kernel
theorem rows1255 : rowsAt 1255 2 = true := by decide +kernel
theorem rows1257 : rowsAt 1257 2 = true := by decide +kernel
theorem rows1259 : rowsAt 1259 2 = true := by decide +kernel

theorem part1245 : shared.Region MenuPage.config 1245 1247 0 2498 := region_at (by decide) rows1245 rfl
theorem part1247 : shared.Region MenuPage.config 1247 1249 0 2498 := region_at (by decide) rows1247 rfl
theorem part1249 : shared.Region MenuPage.config 1249 1251 0 2498 := region_at (by decide) rows1249 rfl
theorem part1251 : shared.Region MenuPage.config 1251 1253 0 2498 := region_at (by decide) rows1251 rfl
theorem part1253 : shared.Region MenuPage.config 1253 1255 0 2498 := region_at (by decide) rows1253 rfl
theorem part1255 : shared.Region MenuPage.config 1255 1257 0 2498 := region_at (by decide) rows1255 rfl
theorem part1257 : shared.Region MenuPage.config 1257 1259 0 2498 := region_at (by decide) rows1257 rfl
theorem part1259 : shared.Region MenuPage.config 1259 1261 0 2498 := region_at (by decide) rows1259 rfl

theorem to1249 : shared.Region MenuPage.config 1245 1249 0 2498 := part1245.rows part1247
theorem to1251 : shared.Region MenuPage.config 1245 1251 0 2498 := to1249.rows part1249
theorem to1253 : shared.Region MenuPage.config 1245 1253 0 2498 := to1251.rows part1251
theorem to1255 : shared.Region MenuPage.config 1245 1255 0 2498 := to1253.rows part1253
theorem to1257 : shared.Region MenuPage.config 1245 1257 0 2498 := to1255.rows part1255
theorem to1259 : shared.Region MenuPage.config 1245 1259 0 2498 := to1257.rows part1257

/-- All rows of this module. -/
theorem region1245 : shared.Region MenuPage.config 1245 1261 0 2498 := to1259.rows part1259

end Domino.Motif.TreeChart
