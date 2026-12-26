module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3245 to 3253 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3245 : rowsAt 3245 2 = true := by decide +kernel
theorem rows3247 : rowsAt 3247 1 = true := by decide +kernel
theorem rows3248 : rowsAt 3248 1 = true := by decide +kernel
theorem rows3249 : rowsAt 3249 1 = true := by decide +kernel
theorem rows3250 : rowsAt 3250 1 = true := by decide +kernel
theorem rows3251 : rowsAt 3251 1 = true := by decide +kernel
theorem rows3252 : rowsAt 3252 1 = true := by decide +kernel
theorem rows3253 : rowsAt 3253 1 = true := by decide +kernel

theorem part3245 : shared.Region MenuPage.config 3245 3247 0 2498 := region_at (by decide) rows3245 rfl
theorem part3247 : shared.Region MenuPage.config 3247 3248 0 2498 := region_at (by decide) rows3247 rfl
theorem part3248 : shared.Region MenuPage.config 3248 3249 0 2498 := region_at (by decide) rows3248 rfl
theorem part3249 : shared.Region MenuPage.config 3249 3250 0 2498 := region_at (by decide) rows3249 rfl
theorem part3250 : shared.Region MenuPage.config 3250 3251 0 2498 := region_at (by decide) rows3250 rfl
theorem part3251 : shared.Region MenuPage.config 3251 3252 0 2498 := region_at (by decide) rows3251 rfl
theorem part3252 : shared.Region MenuPage.config 3252 3253 0 2498 := region_at (by decide) rows3252 rfl
theorem part3253 : shared.Region MenuPage.config 3253 3254 0 2498 := region_at (by decide) rows3253 rfl

theorem to3248 : shared.Region MenuPage.config 3245 3248 0 2498 := part3245.rows part3247
theorem to3249 : shared.Region MenuPage.config 3245 3249 0 2498 := to3248.rows part3248
theorem to3250 : shared.Region MenuPage.config 3245 3250 0 2498 := to3249.rows part3249
theorem to3251 : shared.Region MenuPage.config 3245 3251 0 2498 := to3250.rows part3250
theorem to3252 : shared.Region MenuPage.config 3245 3252 0 2498 := to3251.rows part3251
theorem to3253 : shared.Region MenuPage.config 3245 3253 0 2498 := to3252.rows part3252

/-- All rows of this module. -/
theorem region3245 : shared.Region MenuPage.config 3245 3254 0 2498 := to3253.rows part3253

end Domino.Motif.TreeChart
