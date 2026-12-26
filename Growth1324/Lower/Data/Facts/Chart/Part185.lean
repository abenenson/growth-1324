module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3254 to 3261 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3254 : rowsAt 3254 1 = true := by decide +kernel
theorem rows3255 : rowsAt 3255 1 = true := by decide +kernel
theorem rows3256 : rowsAt 3256 1 = true := by decide +kernel
theorem rows3257 : rowsAt 3257 1 = true := by decide +kernel
theorem rows3258 : rowsAt 3258 1 = true := by decide +kernel
theorem rows3259 : rowsAt 3259 1 = true := by decide +kernel
theorem rows3260 : rowsAt 3260 1 = true := by decide +kernel
theorem rows3261 : rowsAt 3261 1 = true := by decide +kernel

theorem part3254 : shared.Region MenuPage.config 3254 3255 0 2498 := region_at (by decide) rows3254 rfl
theorem part3255 : shared.Region MenuPage.config 3255 3256 0 2498 := region_at (by decide) rows3255 rfl
theorem part3256 : shared.Region MenuPage.config 3256 3257 0 2498 := region_at (by decide) rows3256 rfl
theorem part3257 : shared.Region MenuPage.config 3257 3258 0 2498 := region_at (by decide) rows3257 rfl
theorem part3258 : shared.Region MenuPage.config 3258 3259 0 2498 := region_at (by decide) rows3258 rfl
theorem part3259 : shared.Region MenuPage.config 3259 3260 0 2498 := region_at (by decide) rows3259 rfl
theorem part3260 : shared.Region MenuPage.config 3260 3261 0 2498 := region_at (by decide) rows3260 rfl
theorem part3261 : shared.Region MenuPage.config 3261 3262 0 2498 := region_at (by decide) rows3261 rfl

theorem to3256 : shared.Region MenuPage.config 3254 3256 0 2498 := part3254.rows part3255
theorem to3257 : shared.Region MenuPage.config 3254 3257 0 2498 := to3256.rows part3256
theorem to3258 : shared.Region MenuPage.config 3254 3258 0 2498 := to3257.rows part3257
theorem to3259 : shared.Region MenuPage.config 3254 3259 0 2498 := to3258.rows part3258
theorem to3260 : shared.Region MenuPage.config 3254 3260 0 2498 := to3259.rows part3259
theorem to3261 : shared.Region MenuPage.config 3254 3261 0 2498 := to3260.rows part3260

/-- All rows of this module. -/
theorem region3254 : shared.Region MenuPage.config 3254 3262 0 2498 := to3261.rows part3261

end Domino.Motif.TreeChart
