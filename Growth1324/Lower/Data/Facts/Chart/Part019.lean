module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 457 to 480 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows457 : rowsAt 457 3 = true := by decide +kernel
theorem rows460 : rowsAt 460 3 = true := by decide +kernel
theorem rows463 : rowsAt 463 3 = true := by decide +kernel
theorem rows466 : rowsAt 466 3 = true := by decide +kernel
theorem rows469 : rowsAt 469 3 = true := by decide +kernel
theorem rows472 : rowsAt 472 3 = true := by decide +kernel
theorem rows475 : rowsAt 475 3 = true := by decide +kernel
theorem rows478 : rowsAt 478 3 = true := by decide +kernel

theorem part457 : shared.Region MenuPage.config 457 460 0 2498 := region_at (by decide) rows457 rfl
theorem part460 : shared.Region MenuPage.config 460 463 0 2498 := region_at (by decide) rows460 rfl
theorem part463 : shared.Region MenuPage.config 463 466 0 2498 := region_at (by decide) rows463 rfl
theorem part466 : shared.Region MenuPage.config 466 469 0 2498 := region_at (by decide) rows466 rfl
theorem part469 : shared.Region MenuPage.config 469 472 0 2498 := region_at (by decide) rows469 rfl
theorem part472 : shared.Region MenuPage.config 472 475 0 2498 := region_at (by decide) rows472 rfl
theorem part475 : shared.Region MenuPage.config 475 478 0 2498 := region_at (by decide) rows475 rfl
theorem part478 : shared.Region MenuPage.config 478 481 0 2498 := region_at (by decide) rows478 rfl

theorem to463 : shared.Region MenuPage.config 457 463 0 2498 := part457.rows part460
theorem to466 : shared.Region MenuPage.config 457 466 0 2498 := to463.rows part463
theorem to469 : shared.Region MenuPage.config 457 469 0 2498 := to466.rows part466
theorem to472 : shared.Region MenuPage.config 457 472 0 2498 := to469.rows part469
theorem to475 : shared.Region MenuPage.config 457 475 0 2498 := to472.rows part472
theorem to478 : shared.Region MenuPage.config 457 478 0 2498 := to475.rows part475

/-- All rows of this module. -/
theorem region457 : shared.Region MenuPage.config 457 481 0 2498 := to478.rows part478

end Domino.Motif.TreeChart
