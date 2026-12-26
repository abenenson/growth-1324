module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 337 to 360 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows337 : rowsAt 337 3 = true := by decide +kernel
theorem rows340 : rowsAt 340 3 = true := by decide +kernel
theorem rows343 : rowsAt 343 3 = true := by decide +kernel
theorem rows346 : rowsAt 346 3 = true := by decide +kernel
theorem rows349 : rowsAt 349 3 = true := by decide +kernel
theorem rows352 : rowsAt 352 3 = true := by decide +kernel
theorem rows355 : rowsAt 355 3 = true := by decide +kernel
theorem rows358 : rowsAt 358 3 = true := by decide +kernel

theorem part337 : shared.Region MenuPage.config 337 340 0 2498 := region_at (by decide) rows337 rfl
theorem part340 : shared.Region MenuPage.config 340 343 0 2498 := region_at (by decide) rows340 rfl
theorem part343 : shared.Region MenuPage.config 343 346 0 2498 := region_at (by decide) rows343 rfl
theorem part346 : shared.Region MenuPage.config 346 349 0 2498 := region_at (by decide) rows346 rfl
theorem part349 : shared.Region MenuPage.config 349 352 0 2498 := region_at (by decide) rows349 rfl
theorem part352 : shared.Region MenuPage.config 352 355 0 2498 := region_at (by decide) rows352 rfl
theorem part355 : shared.Region MenuPage.config 355 358 0 2498 := region_at (by decide) rows355 rfl
theorem part358 : shared.Region MenuPage.config 358 361 0 2498 := region_at (by decide) rows358 rfl

theorem to343 : shared.Region MenuPage.config 337 343 0 2498 := part337.rows part340
theorem to346 : shared.Region MenuPage.config 337 346 0 2498 := to343.rows part343
theorem to349 : shared.Region MenuPage.config 337 349 0 2498 := to346.rows part346
theorem to352 : shared.Region MenuPage.config 337 352 0 2498 := to349.rows part349
theorem to355 : shared.Region MenuPage.config 337 355 0 2498 := to352.rows part352
theorem to358 : shared.Region MenuPage.config 337 358 0 2498 := to355.rows part355

/-- All rows of this module. -/
theorem region337 : shared.Region MenuPage.config 337 361 0 2498 := to358.rows part358

end Domino.Motif.TreeChart
