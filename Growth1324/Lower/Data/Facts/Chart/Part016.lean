module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 385 to 408 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows385 : rowsAt 385 3 = true := by decide +kernel
theorem rows388 : rowsAt 388 3 = true := by decide +kernel
theorem rows391 : rowsAt 391 3 = true := by decide +kernel
theorem rows394 : rowsAt 394 3 = true := by decide +kernel
theorem rows397 : rowsAt 397 3 = true := by decide +kernel
theorem rows400 : rowsAt 400 3 = true := by decide +kernel
theorem rows403 : rowsAt 403 3 = true := by decide +kernel
theorem rows406 : rowsAt 406 3 = true := by decide +kernel

theorem part385 : shared.Region MenuPage.config 385 388 0 2498 := region_at (by decide) rows385 rfl
theorem part388 : shared.Region MenuPage.config 388 391 0 2498 := region_at (by decide) rows388 rfl
theorem part391 : shared.Region MenuPage.config 391 394 0 2498 := region_at (by decide) rows391 rfl
theorem part394 : shared.Region MenuPage.config 394 397 0 2498 := region_at (by decide) rows394 rfl
theorem part397 : shared.Region MenuPage.config 397 400 0 2498 := region_at (by decide) rows397 rfl
theorem part400 : shared.Region MenuPage.config 400 403 0 2498 := region_at (by decide) rows400 rfl
theorem part403 : shared.Region MenuPage.config 403 406 0 2498 := region_at (by decide) rows403 rfl
theorem part406 : shared.Region MenuPage.config 406 409 0 2498 := region_at (by decide) rows406 rfl

theorem to391 : shared.Region MenuPage.config 385 391 0 2498 := part385.rows part388
theorem to394 : shared.Region MenuPage.config 385 394 0 2498 := to391.rows part391
theorem to397 : shared.Region MenuPage.config 385 397 0 2498 := to394.rows part394
theorem to400 : shared.Region MenuPage.config 385 400 0 2498 := to397.rows part397
theorem to403 : shared.Region MenuPage.config 385 403 0 2498 := to400.rows part400
theorem to406 : shared.Region MenuPage.config 385 406 0 2498 := to403.rows part403

/-- All rows of this module. -/
theorem region385 : shared.Region MenuPage.config 385 409 0 2498 := to406.rows part406

end Domino.Motif.TreeChart
