module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3213 to 3228 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3213 : rowsAt 3213 2 = true := by decide +kernel
theorem rows3215 : rowsAt 3215 2 = true := by decide +kernel
theorem rows3217 : rowsAt 3217 2 = true := by decide +kernel
theorem rows3219 : rowsAt 3219 2 = true := by decide +kernel
theorem rows3221 : rowsAt 3221 2 = true := by decide +kernel
theorem rows3223 : rowsAt 3223 2 = true := by decide +kernel
theorem rows3225 : rowsAt 3225 2 = true := by decide +kernel
theorem rows3227 : rowsAt 3227 2 = true := by decide +kernel

theorem part3213 : shared.Region MenuPage.config 3213 3215 0 2498 := region_at (by decide) rows3213 rfl
theorem part3215 : shared.Region MenuPage.config 3215 3217 0 2498 := region_at (by decide) rows3215 rfl
theorem part3217 : shared.Region MenuPage.config 3217 3219 0 2498 := region_at (by decide) rows3217 rfl
theorem part3219 : shared.Region MenuPage.config 3219 3221 0 2498 := region_at (by decide) rows3219 rfl
theorem part3221 : shared.Region MenuPage.config 3221 3223 0 2498 := region_at (by decide) rows3221 rfl
theorem part3223 : shared.Region MenuPage.config 3223 3225 0 2498 := region_at (by decide) rows3223 rfl
theorem part3225 : shared.Region MenuPage.config 3225 3227 0 2498 := region_at (by decide) rows3225 rfl
theorem part3227 : shared.Region MenuPage.config 3227 3229 0 2498 := region_at (by decide) rows3227 rfl

theorem to3217 : shared.Region MenuPage.config 3213 3217 0 2498 := part3213.rows part3215
theorem to3219 : shared.Region MenuPage.config 3213 3219 0 2498 := to3217.rows part3217
theorem to3221 : shared.Region MenuPage.config 3213 3221 0 2498 := to3219.rows part3219
theorem to3223 : shared.Region MenuPage.config 3213 3223 0 2498 := to3221.rows part3221
theorem to3225 : shared.Region MenuPage.config 3213 3225 0 2498 := to3223.rows part3223
theorem to3227 : shared.Region MenuPage.config 3213 3227 0 2498 := to3225.rows part3225

/-- All rows of this module. -/
theorem region3213 : shared.Region MenuPage.config 3213 3229 0 2498 := to3227.rows part3227

end Domino.Motif.TreeChart
