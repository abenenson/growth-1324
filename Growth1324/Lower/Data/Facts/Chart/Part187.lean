module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3270 to 3277 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3270 : rowsAt 3270 1 = true := by decide +kernel
theorem rows3271 : rowsAt 3271 1 = true := by decide +kernel
theorem rows3272 : rowsAt 3272 1 = true := by decide +kernel
theorem rows3273 : rowsAt 3273 1 = true := by decide +kernel
theorem rows3274 : rowsAt 3274 1 = true := by decide +kernel
theorem rows3275 : rowsAt 3275 1 = true := by decide +kernel
theorem rows3276 : rowsAt 3276 1 = true := by decide +kernel
theorem rows3277 : rowsAt 3277 1 = true := by decide +kernel

theorem part3270 : shared.Region MenuPage.config 3270 3271 0 2498 := region_at (by decide) rows3270 rfl
theorem part3271 : shared.Region MenuPage.config 3271 3272 0 2498 := region_at (by decide) rows3271 rfl
theorem part3272 : shared.Region MenuPage.config 3272 3273 0 2498 := region_at (by decide) rows3272 rfl
theorem part3273 : shared.Region MenuPage.config 3273 3274 0 2498 := region_at (by decide) rows3273 rfl
theorem part3274 : shared.Region MenuPage.config 3274 3275 0 2498 := region_at (by decide) rows3274 rfl
theorem part3275 : shared.Region MenuPage.config 3275 3276 0 2498 := region_at (by decide) rows3275 rfl
theorem part3276 : shared.Region MenuPage.config 3276 3277 0 2498 := region_at (by decide) rows3276 rfl
theorem part3277 : shared.Region MenuPage.config 3277 3278 0 2498 := region_at (by decide) rows3277 rfl

theorem to3272 : shared.Region MenuPage.config 3270 3272 0 2498 := part3270.rows part3271
theorem to3273 : shared.Region MenuPage.config 3270 3273 0 2498 := to3272.rows part3272
theorem to3274 : shared.Region MenuPage.config 3270 3274 0 2498 := to3273.rows part3273
theorem to3275 : shared.Region MenuPage.config 3270 3275 0 2498 := to3274.rows part3274
theorem to3276 : shared.Region MenuPage.config 3270 3276 0 2498 := to3275.rows part3275
theorem to3277 : shared.Region MenuPage.config 3270 3277 0 2498 := to3276.rows part3276

/-- All rows of this module. -/
theorem region3270 : shared.Region MenuPage.config 3270 3278 0 2498 := to3277.rows part3277

end Domino.Motif.TreeChart
