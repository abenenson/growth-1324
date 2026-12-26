module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 289 to 312 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows289 : rowsAt 289 3 = true := by decide +kernel
theorem rows292 : rowsAt 292 3 = true := by decide +kernel
theorem rows295 : rowsAt 295 3 = true := by decide +kernel
theorem rows298 : rowsAt 298 3 = true := by decide +kernel
theorem rows301 : rowsAt 301 3 = true := by decide +kernel
theorem rows304 : rowsAt 304 3 = true := by decide +kernel
theorem rows307 : rowsAt 307 3 = true := by decide +kernel
theorem rows310 : rowsAt 310 3 = true := by decide +kernel

theorem part289 : shared.Region MenuPage.config 289 292 0 2498 := region_at (by decide) rows289 rfl
theorem part292 : shared.Region MenuPage.config 292 295 0 2498 := region_at (by decide) rows292 rfl
theorem part295 : shared.Region MenuPage.config 295 298 0 2498 := region_at (by decide) rows295 rfl
theorem part298 : shared.Region MenuPage.config 298 301 0 2498 := region_at (by decide) rows298 rfl
theorem part301 : shared.Region MenuPage.config 301 304 0 2498 := region_at (by decide) rows301 rfl
theorem part304 : shared.Region MenuPage.config 304 307 0 2498 := region_at (by decide) rows304 rfl
theorem part307 : shared.Region MenuPage.config 307 310 0 2498 := region_at (by decide) rows307 rfl
theorem part310 : shared.Region MenuPage.config 310 313 0 2498 := region_at (by decide) rows310 rfl

theorem to295 : shared.Region MenuPage.config 289 295 0 2498 := part289.rows part292
theorem to298 : shared.Region MenuPage.config 289 298 0 2498 := to295.rows part295
theorem to301 : shared.Region MenuPage.config 289 301 0 2498 := to298.rows part298
theorem to304 : shared.Region MenuPage.config 289 304 0 2498 := to301.rows part301
theorem to307 : shared.Region MenuPage.config 289 307 0 2498 := to304.rows part304
theorem to310 : shared.Region MenuPage.config 289 310 0 2498 := to307.rows part307

/-- All rows of this module. -/
theorem region289 : shared.Region MenuPage.config 289 313 0 2498 := to310.rows part310

end Domino.Motif.TreeChart
