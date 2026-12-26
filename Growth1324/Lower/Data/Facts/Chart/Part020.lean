module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 481 to 504 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows481 : rowsAt 481 3 = true := by decide +kernel
theorem rows484 : rowsAt 484 3 = true := by decide +kernel
theorem rows487 : rowsAt 487 3 = true := by decide +kernel
theorem rows490 : rowsAt 490 3 = true := by decide +kernel
theorem rows493 : rowsAt 493 3 = true := by decide +kernel
theorem rows496 : rowsAt 496 3 = true := by decide +kernel
theorem rows499 : rowsAt 499 3 = true := by decide +kernel
theorem rows502 : rowsAt 502 3 = true := by decide +kernel

theorem part481 : shared.Region MenuPage.config 481 484 0 2498 := region_at (by decide) rows481 rfl
theorem part484 : shared.Region MenuPage.config 484 487 0 2498 := region_at (by decide) rows484 rfl
theorem part487 : shared.Region MenuPage.config 487 490 0 2498 := region_at (by decide) rows487 rfl
theorem part490 : shared.Region MenuPage.config 490 493 0 2498 := region_at (by decide) rows490 rfl
theorem part493 : shared.Region MenuPage.config 493 496 0 2498 := region_at (by decide) rows493 rfl
theorem part496 : shared.Region MenuPage.config 496 499 0 2498 := region_at (by decide) rows496 rfl
theorem part499 : shared.Region MenuPage.config 499 502 0 2498 := region_at (by decide) rows499 rfl
theorem part502 : shared.Region MenuPage.config 502 505 0 2498 := region_at (by decide) rows502 rfl

theorem to487 : shared.Region MenuPage.config 481 487 0 2498 := part481.rows part484
theorem to490 : shared.Region MenuPage.config 481 490 0 2498 := to487.rows part487
theorem to493 : shared.Region MenuPage.config 481 493 0 2498 := to490.rows part490
theorem to496 : shared.Region MenuPage.config 481 496 0 2498 := to493.rows part493
theorem to499 : shared.Region MenuPage.config 481 499 0 2498 := to496.rows part496
theorem to502 : shared.Region MenuPage.config 481 502 0 2498 := to499.rows part499

/-- All rows of this module. -/
theorem region481 : shared.Region MenuPage.config 481 505 0 2498 := to502.rows part502

end Domino.Motif.TreeChart
