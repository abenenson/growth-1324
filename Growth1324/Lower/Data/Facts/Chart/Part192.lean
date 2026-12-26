module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3310 to 3312 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3310 : rowsAt 3310 1 = true := by decide +kernel
theorem rows3311 : rowsAt 3311 1 = true := by decide +kernel
theorem rows3312 : rowsAt 3312 1 = true := by decide +kernel

theorem part3310 : shared.Region MenuPage.config 3310 3311 0 2498 := region_at (by decide) rows3310 rfl
theorem part3311 : shared.Region MenuPage.config 3311 3312 0 2498 := region_at (by decide) rows3311 rfl
theorem part3312 : shared.Region MenuPage.config 3312 3313 0 2498 := region_at (by decide) rows3312 rfl

theorem to3312 : shared.Region MenuPage.config 3310 3312 0 2498 := part3310.rows part3311

/-- All rows of this module. -/
theorem region3310 : shared.Region MenuPage.config 3310 3313 0 2498 := to3312.rows part3312

end Domino.Motif.TreeChart
