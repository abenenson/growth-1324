module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3278 to 3285 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3278 : rowsAt 3278 1 = true := by decide +kernel
theorem rows3279 : rowsAt 3279 1 = true := by decide +kernel
theorem rows3280 : rowsAt 3280 1 = true := by decide +kernel
theorem rows3281 : rowsAt 3281 1 = true := by decide +kernel
theorem rows3282 : rowsAt 3282 1 = true := by decide +kernel
theorem rows3283 : rowsAt 3283 1 = true := by decide +kernel
theorem rows3284 : rowsAt 3284 1 = true := by decide +kernel
theorem rows3285 : rowsAt 3285 1 = true := by decide +kernel

theorem part3278 : shared.Region MenuPage.config 3278 3279 0 2498 := region_at (by decide) rows3278 rfl
theorem part3279 : shared.Region MenuPage.config 3279 3280 0 2498 := region_at (by decide) rows3279 rfl
theorem part3280 : shared.Region MenuPage.config 3280 3281 0 2498 := region_at (by decide) rows3280 rfl
theorem part3281 : shared.Region MenuPage.config 3281 3282 0 2498 := region_at (by decide) rows3281 rfl
theorem part3282 : shared.Region MenuPage.config 3282 3283 0 2498 := region_at (by decide) rows3282 rfl
theorem part3283 : shared.Region MenuPage.config 3283 3284 0 2498 := region_at (by decide) rows3283 rfl
theorem part3284 : shared.Region MenuPage.config 3284 3285 0 2498 := region_at (by decide) rows3284 rfl
theorem part3285 : shared.Region MenuPage.config 3285 3286 0 2498 := region_at (by decide) rows3285 rfl

theorem to3280 : shared.Region MenuPage.config 3278 3280 0 2498 := part3278.rows part3279
theorem to3281 : shared.Region MenuPage.config 3278 3281 0 2498 := to3280.rows part3280
theorem to3282 : shared.Region MenuPage.config 3278 3282 0 2498 := to3281.rows part3281
theorem to3283 : shared.Region MenuPage.config 3278 3283 0 2498 := to3282.rows part3282
theorem to3284 : shared.Region MenuPage.config 3278 3284 0 2498 := to3283.rows part3283
theorem to3285 : shared.Region MenuPage.config 3278 3285 0 2498 := to3284.rows part3284

/-- All rows of this module. -/
theorem region3278 : shared.Region MenuPage.config 3278 3286 0 2498 := to3285.rows part3285

end Domino.Motif.TreeChart
