module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3262 to 3269 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3262 : rowsAt 3262 1 = true := by decide +kernel
theorem rows3263 : rowsAt 3263 1 = true := by decide +kernel
theorem rows3264 : rowsAt 3264 1 = true := by decide +kernel
theorem rows3265 : rowsAt 3265 1 = true := by decide +kernel
theorem rows3266 : rowsAt 3266 1 = true := by decide +kernel
theorem rows3267 : rowsAt 3267 1 = true := by decide +kernel
theorem rows3268 : rowsAt 3268 1 = true := by decide +kernel
theorem rows3269 : rowsAt 3269 1 = true := by decide +kernel

theorem part3262 : shared.Region MenuPage.config 3262 3263 0 2498 := region_at (by decide) rows3262 rfl
theorem part3263 : shared.Region MenuPage.config 3263 3264 0 2498 := region_at (by decide) rows3263 rfl
theorem part3264 : shared.Region MenuPage.config 3264 3265 0 2498 := region_at (by decide) rows3264 rfl
theorem part3265 : shared.Region MenuPage.config 3265 3266 0 2498 := region_at (by decide) rows3265 rfl
theorem part3266 : shared.Region MenuPage.config 3266 3267 0 2498 := region_at (by decide) rows3266 rfl
theorem part3267 : shared.Region MenuPage.config 3267 3268 0 2498 := region_at (by decide) rows3267 rfl
theorem part3268 : shared.Region MenuPage.config 3268 3269 0 2498 := region_at (by decide) rows3268 rfl
theorem part3269 : shared.Region MenuPage.config 3269 3270 0 2498 := region_at (by decide) rows3269 rfl

theorem to3264 : shared.Region MenuPage.config 3262 3264 0 2498 := part3262.rows part3263
theorem to3265 : shared.Region MenuPage.config 3262 3265 0 2498 := to3264.rows part3264
theorem to3266 : shared.Region MenuPage.config 3262 3266 0 2498 := to3265.rows part3265
theorem to3267 : shared.Region MenuPage.config 3262 3267 0 2498 := to3266.rows part3266
theorem to3268 : shared.Region MenuPage.config 3262 3268 0 2498 := to3267.rows part3267
theorem to3269 : shared.Region MenuPage.config 3262 3269 0 2498 := to3268.rows part3268

/-- All rows of this module. -/
theorem region3262 : shared.Region MenuPage.config 3262 3270 0 2498 := to3269.rows part3269

end Domino.Motif.TreeChart
