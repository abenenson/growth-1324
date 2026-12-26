module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3294 to 3301 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3294 : rowsAt 3294 1 = true := by decide +kernel
theorem rows3295 : rowsAt 3295 1 = true := by decide +kernel
theorem rows3296 : rowsAt 3296 1 = true := by decide +kernel
theorem rows3297 : rowsAt 3297 1 = true := by decide +kernel
theorem rows3298 : rowsAt 3298 1 = true := by decide +kernel
theorem rows3299 : rowsAt 3299 1 = true := by decide +kernel
theorem rows3300 : rowsAt 3300 1 = true := by decide +kernel
theorem rows3301 : rowsAt 3301 1 = true := by decide +kernel

theorem part3294 : shared.Region MenuPage.config 3294 3295 0 2498 := region_at (by decide) rows3294 rfl
theorem part3295 : shared.Region MenuPage.config 3295 3296 0 2498 := region_at (by decide) rows3295 rfl
theorem part3296 : shared.Region MenuPage.config 3296 3297 0 2498 := region_at (by decide) rows3296 rfl
theorem part3297 : shared.Region MenuPage.config 3297 3298 0 2498 := region_at (by decide) rows3297 rfl
theorem part3298 : shared.Region MenuPage.config 3298 3299 0 2498 := region_at (by decide) rows3298 rfl
theorem part3299 : shared.Region MenuPage.config 3299 3300 0 2498 := region_at (by decide) rows3299 rfl
theorem part3300 : shared.Region MenuPage.config 3300 3301 0 2498 := region_at (by decide) rows3300 rfl
theorem part3301 : shared.Region MenuPage.config 3301 3302 0 2498 := region_at (by decide) rows3301 rfl

theorem to3296 : shared.Region MenuPage.config 3294 3296 0 2498 := part3294.rows part3295
theorem to3297 : shared.Region MenuPage.config 3294 3297 0 2498 := to3296.rows part3296
theorem to3298 : shared.Region MenuPage.config 3294 3298 0 2498 := to3297.rows part3297
theorem to3299 : shared.Region MenuPage.config 3294 3299 0 2498 := to3298.rows part3298
theorem to3300 : shared.Region MenuPage.config 3294 3300 0 2498 := to3299.rows part3299
theorem to3301 : shared.Region MenuPage.config 3294 3301 0 2498 := to3300.rows part3300

/-- All rows of this module. -/
theorem region3294 : shared.Region MenuPage.config 3294 3302 0 2498 := to3301.rows part3301

end Domino.Motif.TreeChart
