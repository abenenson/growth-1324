module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 313 to 336 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows313 : rowsAt 313 3 = true := by decide +kernel
theorem rows316 : rowsAt 316 3 = true := by decide +kernel
theorem rows319 : rowsAt 319 3 = true := by decide +kernel
theorem rows322 : rowsAt 322 3 = true := by decide +kernel
theorem rows325 : rowsAt 325 3 = true := by decide +kernel
theorem rows328 : rowsAt 328 3 = true := by decide +kernel
theorem rows331 : rowsAt 331 3 = true := by decide +kernel
theorem rows334 : rowsAt 334 3 = true := by decide +kernel

theorem part313 : shared.Region MenuPage.config 313 316 0 2498 := region_at (by decide) rows313 rfl
theorem part316 : shared.Region MenuPage.config 316 319 0 2498 := region_at (by decide) rows316 rfl
theorem part319 : shared.Region MenuPage.config 319 322 0 2498 := region_at (by decide) rows319 rfl
theorem part322 : shared.Region MenuPage.config 322 325 0 2498 := region_at (by decide) rows322 rfl
theorem part325 : shared.Region MenuPage.config 325 328 0 2498 := region_at (by decide) rows325 rfl
theorem part328 : shared.Region MenuPage.config 328 331 0 2498 := region_at (by decide) rows328 rfl
theorem part331 : shared.Region MenuPage.config 331 334 0 2498 := region_at (by decide) rows331 rfl
theorem part334 : shared.Region MenuPage.config 334 337 0 2498 := region_at (by decide) rows334 rfl

theorem to319 : shared.Region MenuPage.config 313 319 0 2498 := part313.rows part316
theorem to322 : shared.Region MenuPage.config 313 322 0 2498 := to319.rows part319
theorem to325 : shared.Region MenuPage.config 313 325 0 2498 := to322.rows part322
theorem to328 : shared.Region MenuPage.config 313 328 0 2498 := to325.rows part325
theorem to331 : shared.Region MenuPage.config 313 331 0 2498 := to328.rows part328
theorem to334 : shared.Region MenuPage.config 313 334 0 2498 := to331.rows part331

/-- All rows of this module. -/
theorem region313 : shared.Region MenuPage.config 313 337 0 2498 := to334.rows part334

end Domino.Motif.TreeChart
