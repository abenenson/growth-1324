module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 577 to 600 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows577 : rowsAt 577 3 = true := by decide +kernel
theorem rows580 : rowsAt 580 3 = true := by decide +kernel
theorem rows583 : rowsAt 583 3 = true := by decide +kernel
theorem rows586 : rowsAt 586 3 = true := by decide +kernel
theorem rows589 : rowsAt 589 3 = true := by decide +kernel
theorem rows592 : rowsAt 592 3 = true := by decide +kernel
theorem rows595 : rowsAt 595 3 = true := by decide +kernel
theorem rows598 : rowsAt 598 3 = true := by decide +kernel

theorem part577 : shared.Region MenuPage.config 577 580 0 2498 := region_at (by decide) rows577 rfl
theorem part580 : shared.Region MenuPage.config 580 583 0 2498 := region_at (by decide) rows580 rfl
theorem part583 : shared.Region MenuPage.config 583 586 0 2498 := region_at (by decide) rows583 rfl
theorem part586 : shared.Region MenuPage.config 586 589 0 2498 := region_at (by decide) rows586 rfl
theorem part589 : shared.Region MenuPage.config 589 592 0 2498 := region_at (by decide) rows589 rfl
theorem part592 : shared.Region MenuPage.config 592 595 0 2498 := region_at (by decide) rows592 rfl
theorem part595 : shared.Region MenuPage.config 595 598 0 2498 := region_at (by decide) rows595 rfl
theorem part598 : shared.Region MenuPage.config 598 601 0 2498 := region_at (by decide) rows598 rfl

theorem to583 : shared.Region MenuPage.config 577 583 0 2498 := part577.rows part580
theorem to586 : shared.Region MenuPage.config 577 586 0 2498 := to583.rows part583
theorem to589 : shared.Region MenuPage.config 577 589 0 2498 := to586.rows part586
theorem to592 : shared.Region MenuPage.config 577 592 0 2498 := to589.rows part589
theorem to595 : shared.Region MenuPage.config 577 595 0 2498 := to592.rows part592
theorem to598 : shared.Region MenuPage.config 577 598 0 2498 := to595.rows part595

/-- All rows of this module. -/
theorem region577 : shared.Region MenuPage.config 577 601 0 2498 := to598.rows part598

end Domino.Motif.TreeChart
