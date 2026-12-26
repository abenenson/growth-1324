module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 265 to 288 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows265 : rowsAt 265 3 = true := by decide +kernel
theorem rows268 : rowsAt 268 3 = true := by decide +kernel
theorem rows271 : rowsAt 271 3 = true := by decide +kernel
theorem rows274 : rowsAt 274 3 = true := by decide +kernel
theorem rows277 : rowsAt 277 3 = true := by decide +kernel
theorem rows280 : rowsAt 280 3 = true := by decide +kernel
theorem rows283 : rowsAt 283 3 = true := by decide +kernel
theorem rows286 : rowsAt 286 3 = true := by decide +kernel

theorem part265 : shared.Region MenuPage.config 265 268 0 2498 := region_at (by decide) rows265 rfl
theorem part268 : shared.Region MenuPage.config 268 271 0 2498 := region_at (by decide) rows268 rfl
theorem part271 : shared.Region MenuPage.config 271 274 0 2498 := region_at (by decide) rows271 rfl
theorem part274 : shared.Region MenuPage.config 274 277 0 2498 := region_at (by decide) rows274 rfl
theorem part277 : shared.Region MenuPage.config 277 280 0 2498 := region_at (by decide) rows277 rfl
theorem part280 : shared.Region MenuPage.config 280 283 0 2498 := region_at (by decide) rows280 rfl
theorem part283 : shared.Region MenuPage.config 283 286 0 2498 := region_at (by decide) rows283 rfl
theorem part286 : shared.Region MenuPage.config 286 289 0 2498 := region_at (by decide) rows286 rfl

theorem to271 : shared.Region MenuPage.config 265 271 0 2498 := part265.rows part268
theorem to274 : shared.Region MenuPage.config 265 274 0 2498 := to271.rows part271
theorem to277 : shared.Region MenuPage.config 265 277 0 2498 := to274.rows part274
theorem to280 : shared.Region MenuPage.config 265 280 0 2498 := to277.rows part277
theorem to283 : shared.Region MenuPage.config 265 283 0 2498 := to280.rows part280
theorem to286 : shared.Region MenuPage.config 265 286 0 2498 := to283.rows part283

/-- All rows of this module. -/
theorem region265 : shared.Region MenuPage.config 265 289 0 2498 := to286.rows part286

end Domino.Motif.TreeChart
