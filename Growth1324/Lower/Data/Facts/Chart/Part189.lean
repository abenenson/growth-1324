module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3286 to 3293 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3286 : rowsAt 3286 1 = true := by decide +kernel
theorem rows3287 : rowsAt 3287 1 = true := by decide +kernel
theorem rows3288 : rowsAt 3288 1 = true := by decide +kernel
theorem rows3289 : rowsAt 3289 1 = true := by decide +kernel
theorem rows3290 : rowsAt 3290 1 = true := by decide +kernel
theorem rows3291 : rowsAt 3291 1 = true := by decide +kernel
theorem rows3292 : rowsAt 3292 1 = true := by decide +kernel
theorem rows3293 : rowsAt 3293 1 = true := by decide +kernel

theorem part3286 : shared.Region MenuPage.config 3286 3287 0 2498 := region_at (by decide) rows3286 rfl
theorem part3287 : shared.Region MenuPage.config 3287 3288 0 2498 := region_at (by decide) rows3287 rfl
theorem part3288 : shared.Region MenuPage.config 3288 3289 0 2498 := region_at (by decide) rows3288 rfl
theorem part3289 : shared.Region MenuPage.config 3289 3290 0 2498 := region_at (by decide) rows3289 rfl
theorem part3290 : shared.Region MenuPage.config 3290 3291 0 2498 := region_at (by decide) rows3290 rfl
theorem part3291 : shared.Region MenuPage.config 3291 3292 0 2498 := region_at (by decide) rows3291 rfl
theorem part3292 : shared.Region MenuPage.config 3292 3293 0 2498 := region_at (by decide) rows3292 rfl
theorem part3293 : shared.Region MenuPage.config 3293 3294 0 2498 := region_at (by decide) rows3293 rfl

theorem to3288 : shared.Region MenuPage.config 3286 3288 0 2498 := part3286.rows part3287
theorem to3289 : shared.Region MenuPage.config 3286 3289 0 2498 := to3288.rows part3288
theorem to3290 : shared.Region MenuPage.config 3286 3290 0 2498 := to3289.rows part3289
theorem to3291 : shared.Region MenuPage.config 3286 3291 0 2498 := to3290.rows part3290
theorem to3292 : shared.Region MenuPage.config 3286 3292 0 2498 := to3291.rows part3291
theorem to3293 : shared.Region MenuPage.config 3286 3293 0 2498 := to3292.rows part3292

/-- All rows of this module. -/
theorem region3286 : shared.Region MenuPage.config 3286 3294 0 2498 := to3293.rows part3293

end Domino.Motif.TreeChart
