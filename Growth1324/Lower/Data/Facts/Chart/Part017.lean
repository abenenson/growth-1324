module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 409 to 432 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows409 : rowsAt 409 3 = true := by decide +kernel
theorem rows412 : rowsAt 412 3 = true := by decide +kernel
theorem rows415 : rowsAt 415 3 = true := by decide +kernel
theorem rows418 : rowsAt 418 3 = true := by decide +kernel
theorem rows421 : rowsAt 421 3 = true := by decide +kernel
theorem rows424 : rowsAt 424 3 = true := by decide +kernel
theorem rows427 : rowsAt 427 3 = true := by decide +kernel
theorem rows430 : rowsAt 430 3 = true := by decide +kernel

theorem part409 : shared.Region MenuPage.config 409 412 0 2498 := region_at (by decide) rows409 rfl
theorem part412 : shared.Region MenuPage.config 412 415 0 2498 := region_at (by decide) rows412 rfl
theorem part415 : shared.Region MenuPage.config 415 418 0 2498 := region_at (by decide) rows415 rfl
theorem part418 : shared.Region MenuPage.config 418 421 0 2498 := region_at (by decide) rows418 rfl
theorem part421 : shared.Region MenuPage.config 421 424 0 2498 := region_at (by decide) rows421 rfl
theorem part424 : shared.Region MenuPage.config 424 427 0 2498 := region_at (by decide) rows424 rfl
theorem part427 : shared.Region MenuPage.config 427 430 0 2498 := region_at (by decide) rows427 rfl
theorem part430 : shared.Region MenuPage.config 430 433 0 2498 := region_at (by decide) rows430 rfl

theorem to415 : shared.Region MenuPage.config 409 415 0 2498 := part409.rows part412
theorem to418 : shared.Region MenuPage.config 409 418 0 2498 := to415.rows part415
theorem to421 : shared.Region MenuPage.config 409 421 0 2498 := to418.rows part418
theorem to424 : shared.Region MenuPage.config 409 424 0 2498 := to421.rows part421
theorem to427 : shared.Region MenuPage.config 409 427 0 2498 := to424.rows part424
theorem to430 : shared.Region MenuPage.config 409 430 0 2498 := to427.rows part427

/-- All rows of this module. -/
theorem region409 : shared.Region MenuPage.config 409 433 0 2498 := to430.rows part430

end Domino.Motif.TreeChart
