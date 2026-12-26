module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 601 to 624 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows601 : rowsAt 601 3 = true := by decide +kernel
theorem rows604 : rowsAt 604 3 = true := by decide +kernel
theorem rows607 : rowsAt 607 3 = true := by decide +kernel
theorem rows610 : rowsAt 610 3 = true := by decide +kernel
theorem rows613 : rowsAt 613 3 = true := by decide +kernel
theorem rows616 : rowsAt 616 3 = true := by decide +kernel
theorem rows619 : rowsAt 619 3 = true := by decide +kernel
theorem rows622 : rowsAt 622 3 = true := by decide +kernel

theorem part601 : shared.Region MenuPage.config 601 604 0 2498 := region_at (by decide) rows601 rfl
theorem part604 : shared.Region MenuPage.config 604 607 0 2498 := region_at (by decide) rows604 rfl
theorem part607 : shared.Region MenuPage.config 607 610 0 2498 := region_at (by decide) rows607 rfl
theorem part610 : shared.Region MenuPage.config 610 613 0 2498 := region_at (by decide) rows610 rfl
theorem part613 : shared.Region MenuPage.config 613 616 0 2498 := region_at (by decide) rows613 rfl
theorem part616 : shared.Region MenuPage.config 616 619 0 2498 := region_at (by decide) rows616 rfl
theorem part619 : shared.Region MenuPage.config 619 622 0 2498 := region_at (by decide) rows619 rfl
theorem part622 : shared.Region MenuPage.config 622 625 0 2498 := region_at (by decide) rows622 rfl

theorem to607 : shared.Region MenuPage.config 601 607 0 2498 := part601.rows part604
theorem to610 : shared.Region MenuPage.config 601 610 0 2498 := to607.rows part607
theorem to613 : shared.Region MenuPage.config 601 613 0 2498 := to610.rows part610
theorem to616 : shared.Region MenuPage.config 601 616 0 2498 := to613.rows part613
theorem to619 : shared.Region MenuPage.config 601 619 0 2498 := to616.rows part616
theorem to622 : shared.Region MenuPage.config 601 622 0 2498 := to619.rows part619

/-- All rows of this module. -/
theorem region601 : shared.Region MenuPage.config 601 625 0 2498 := to622.rows part622

end Domino.Motif.TreeChart
