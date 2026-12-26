module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 361 to 384 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows361 : rowsAt 361 3 = true := by decide +kernel
theorem rows364 : rowsAt 364 3 = true := by decide +kernel
theorem rows367 : rowsAt 367 3 = true := by decide +kernel
theorem rows370 : rowsAt 370 3 = true := by decide +kernel
theorem rows373 : rowsAt 373 3 = true := by decide +kernel
theorem rows376 : rowsAt 376 3 = true := by decide +kernel
theorem rows379 : rowsAt 379 3 = true := by decide +kernel
theorem rows382 : rowsAt 382 3 = true := by decide +kernel

theorem part361 : shared.Region MenuPage.config 361 364 0 2498 := region_at (by decide) rows361 rfl
theorem part364 : shared.Region MenuPage.config 364 367 0 2498 := region_at (by decide) rows364 rfl
theorem part367 : shared.Region MenuPage.config 367 370 0 2498 := region_at (by decide) rows367 rfl
theorem part370 : shared.Region MenuPage.config 370 373 0 2498 := region_at (by decide) rows370 rfl
theorem part373 : shared.Region MenuPage.config 373 376 0 2498 := region_at (by decide) rows373 rfl
theorem part376 : shared.Region MenuPage.config 376 379 0 2498 := region_at (by decide) rows376 rfl
theorem part379 : shared.Region MenuPage.config 379 382 0 2498 := region_at (by decide) rows379 rfl
theorem part382 : shared.Region MenuPage.config 382 385 0 2498 := region_at (by decide) rows382 rfl

theorem to367 : shared.Region MenuPage.config 361 367 0 2498 := part361.rows part364
theorem to370 : shared.Region MenuPage.config 361 370 0 2498 := to367.rows part367
theorem to373 : shared.Region MenuPage.config 361 373 0 2498 := to370.rows part370
theorem to376 : shared.Region MenuPage.config 361 376 0 2498 := to373.rows part373
theorem to379 : shared.Region MenuPage.config 361 379 0 2498 := to376.rows part376
theorem to382 : shared.Region MenuPage.config 361 382 0 2498 := to379.rows part379

/-- All rows of this module. -/
theorem region361 : shared.Region MenuPage.config 361 385 0 2498 := to382.rows part382

end Domino.Motif.TreeChart
