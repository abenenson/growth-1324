module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 625 to 648 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows625 : rowsAt 625 3 = true := by decide +kernel
theorem rows628 : rowsAt 628 3 = true := by decide +kernel
theorem rows631 : rowsAt 631 3 = true := by decide +kernel
theorem rows634 : rowsAt 634 3 = true := by decide +kernel
theorem rows637 : rowsAt 637 3 = true := by decide +kernel
theorem rows640 : rowsAt 640 3 = true := by decide +kernel
theorem rows643 : rowsAt 643 3 = true := by decide +kernel
theorem rows646 : rowsAt 646 3 = true := by decide +kernel

theorem part625 : shared.Region MenuPage.config 625 628 0 2498 := region_at (by decide) rows625 rfl
theorem part628 : shared.Region MenuPage.config 628 631 0 2498 := region_at (by decide) rows628 rfl
theorem part631 : shared.Region MenuPage.config 631 634 0 2498 := region_at (by decide) rows631 rfl
theorem part634 : shared.Region MenuPage.config 634 637 0 2498 := region_at (by decide) rows634 rfl
theorem part637 : shared.Region MenuPage.config 637 640 0 2498 := region_at (by decide) rows637 rfl
theorem part640 : shared.Region MenuPage.config 640 643 0 2498 := region_at (by decide) rows640 rfl
theorem part643 : shared.Region MenuPage.config 643 646 0 2498 := region_at (by decide) rows643 rfl
theorem part646 : shared.Region MenuPage.config 646 649 0 2498 := region_at (by decide) rows646 rfl

theorem to631 : shared.Region MenuPage.config 625 631 0 2498 := part625.rows part628
theorem to634 : shared.Region MenuPage.config 625 634 0 2498 := to631.rows part631
theorem to637 : shared.Region MenuPage.config 625 637 0 2498 := to634.rows part634
theorem to640 : shared.Region MenuPage.config 625 640 0 2498 := to637.rows part637
theorem to643 : shared.Region MenuPage.config 625 643 0 2498 := to640.rows part640
theorem to646 : shared.Region MenuPage.config 625 646 0 2498 := to643.rows part643

/-- All rows of this module. -/
theorem region625 : shared.Region MenuPage.config 625 649 0 2498 := to646.rows part646

end Domino.Motif.TreeChart
