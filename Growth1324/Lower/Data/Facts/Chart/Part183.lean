module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3229 to 3244 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3229 : rowsAt 3229 2 = true := by decide +kernel
theorem rows3231 : rowsAt 3231 2 = true := by decide +kernel
theorem rows3233 : rowsAt 3233 2 = true := by decide +kernel
theorem rows3235 : rowsAt 3235 2 = true := by decide +kernel
theorem rows3237 : rowsAt 3237 2 = true := by decide +kernel
theorem rows3239 : rowsAt 3239 2 = true := by decide +kernel
theorem rows3241 : rowsAt 3241 2 = true := by decide +kernel
theorem rows3243 : rowsAt 3243 2 = true := by decide +kernel

theorem part3229 : shared.Region MenuPage.config 3229 3231 0 2498 := region_at (by decide) rows3229 rfl
theorem part3231 : shared.Region MenuPage.config 3231 3233 0 2498 := region_at (by decide) rows3231 rfl
theorem part3233 : shared.Region MenuPage.config 3233 3235 0 2498 := region_at (by decide) rows3233 rfl
theorem part3235 : shared.Region MenuPage.config 3235 3237 0 2498 := region_at (by decide) rows3235 rfl
theorem part3237 : shared.Region MenuPage.config 3237 3239 0 2498 := region_at (by decide) rows3237 rfl
theorem part3239 : shared.Region MenuPage.config 3239 3241 0 2498 := region_at (by decide) rows3239 rfl
theorem part3241 : shared.Region MenuPage.config 3241 3243 0 2498 := region_at (by decide) rows3241 rfl
theorem part3243 : shared.Region MenuPage.config 3243 3245 0 2498 := region_at (by decide) rows3243 rfl

theorem to3233 : shared.Region MenuPage.config 3229 3233 0 2498 := part3229.rows part3231
theorem to3235 : shared.Region MenuPage.config 3229 3235 0 2498 := to3233.rows part3233
theorem to3237 : shared.Region MenuPage.config 3229 3237 0 2498 := to3235.rows part3235
theorem to3239 : shared.Region MenuPage.config 3229 3239 0 2498 := to3237.rows part3237
theorem to3241 : shared.Region MenuPage.config 3229 3241 0 2498 := to3239.rows part3239
theorem to3243 : shared.Region MenuPage.config 3229 3243 0 2498 := to3241.rows part3241

/-- All rows of this module. -/
theorem region3229 : shared.Region MenuPage.config 3229 3245 0 2498 := to3243.rows part3243

end Domino.Motif.TreeChart
