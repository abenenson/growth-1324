module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3302 to 3309 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3302 : rowsAt 3302 1 = true := by decide +kernel
theorem rows3303 : rowsAt 3303 1 = true := by decide +kernel
theorem rows3304 : rowsAt 3304 1 = true := by decide +kernel
theorem rows3305 : rowsAt 3305 1 = true := by decide +kernel
theorem rows3306 : rowsAt 3306 1 = true := by decide +kernel
theorem rows3307 : rowsAt 3307 1 = true := by decide +kernel
theorem rows3308 : rowsAt 3308 1 = true := by decide +kernel
theorem rows3309 : rowsAt 3309 1 = true := by decide +kernel

theorem part3302 : shared.Region MenuPage.config 3302 3303 0 2498 := region_at (by decide) rows3302 rfl
theorem part3303 : shared.Region MenuPage.config 3303 3304 0 2498 := region_at (by decide) rows3303 rfl
theorem part3304 : shared.Region MenuPage.config 3304 3305 0 2498 := region_at (by decide) rows3304 rfl
theorem part3305 : shared.Region MenuPage.config 3305 3306 0 2498 := region_at (by decide) rows3305 rfl
theorem part3306 : shared.Region MenuPage.config 3306 3307 0 2498 := region_at (by decide) rows3306 rfl
theorem part3307 : shared.Region MenuPage.config 3307 3308 0 2498 := region_at (by decide) rows3307 rfl
theorem part3308 : shared.Region MenuPage.config 3308 3309 0 2498 := region_at (by decide) rows3308 rfl
theorem part3309 : shared.Region MenuPage.config 3309 3310 0 2498 := region_at (by decide) rows3309 rfl

theorem to3304 : shared.Region MenuPage.config 3302 3304 0 2498 := part3302.rows part3303
theorem to3305 : shared.Region MenuPage.config 3302 3305 0 2498 := to3304.rows part3304
theorem to3306 : shared.Region MenuPage.config 3302 3306 0 2498 := to3305.rows part3305
theorem to3307 : shared.Region MenuPage.config 3302 3307 0 2498 := to3306.rows part3306
theorem to3308 : shared.Region MenuPage.config 3302 3308 0 2498 := to3307.rows part3307
theorem to3309 : shared.Region MenuPage.config 3302 3309 0 2498 := to3308.rows part3308

/-- All rows of this module. -/
theorem region3302 : shared.Region MenuPage.config 3302 3310 0 2498 := to3309.rows part3309

end Domino.Motif.TreeChart
