module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1229 to 1244 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1229 : rowsAt 1229 2 = true := by decide +kernel
theorem rows1231 : rowsAt 1231 2 = true := by decide +kernel
theorem rows1233 : rowsAt 1233 2 = true := by decide +kernel
theorem rows1235 : rowsAt 1235 2 = true := by decide +kernel
theorem rows1237 : rowsAt 1237 2 = true := by decide +kernel
theorem rows1239 : rowsAt 1239 2 = true := by decide +kernel
theorem rows1241 : rowsAt 1241 2 = true := by decide +kernel
theorem rows1243 : rowsAt 1243 2 = true := by decide +kernel

theorem part1229 : shared.Region MenuPage.config 1229 1231 0 2498 := region_at (by decide) rows1229 rfl
theorem part1231 : shared.Region MenuPage.config 1231 1233 0 2498 := region_at (by decide) rows1231 rfl
theorem part1233 : shared.Region MenuPage.config 1233 1235 0 2498 := region_at (by decide) rows1233 rfl
theorem part1235 : shared.Region MenuPage.config 1235 1237 0 2498 := region_at (by decide) rows1235 rfl
theorem part1237 : shared.Region MenuPage.config 1237 1239 0 2498 := region_at (by decide) rows1237 rfl
theorem part1239 : shared.Region MenuPage.config 1239 1241 0 2498 := region_at (by decide) rows1239 rfl
theorem part1241 : shared.Region MenuPage.config 1241 1243 0 2498 := region_at (by decide) rows1241 rfl
theorem part1243 : shared.Region MenuPage.config 1243 1245 0 2498 := region_at (by decide) rows1243 rfl

theorem to1233 : shared.Region MenuPage.config 1229 1233 0 2498 := part1229.rows part1231
theorem to1235 : shared.Region MenuPage.config 1229 1235 0 2498 := to1233.rows part1233
theorem to1237 : shared.Region MenuPage.config 1229 1237 0 2498 := to1235.rows part1235
theorem to1239 : shared.Region MenuPage.config 1229 1239 0 2498 := to1237.rows part1237
theorem to1241 : shared.Region MenuPage.config 1229 1241 0 2498 := to1239.rows part1239
theorem to1243 : shared.Region MenuPage.config 1229 1243 0 2498 := to1241.rows part1241

/-- All rows of this module. -/
theorem region1229 : shared.Region MenuPage.config 1229 1245 0 2498 := to1243.rows part1243

end Domino.Motif.TreeChart
