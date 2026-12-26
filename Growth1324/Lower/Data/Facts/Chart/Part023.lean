module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 553 to 576 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows553 : rowsAt 553 3 = true := by decide +kernel
theorem rows556 : rowsAt 556 3 = true := by decide +kernel
theorem rows559 : rowsAt 559 3 = true := by decide +kernel
theorem rows562 : rowsAt 562 3 = true := by decide +kernel
theorem rows565 : rowsAt 565 3 = true := by decide +kernel
theorem rows568 : rowsAt 568 3 = true := by decide +kernel
theorem rows571 : rowsAt 571 3 = true := by decide +kernel
theorem rows574 : rowsAt 574 3 = true := by decide +kernel

theorem part553 : shared.Region MenuPage.config 553 556 0 2498 := region_at (by decide) rows553 rfl
theorem part556 : shared.Region MenuPage.config 556 559 0 2498 := region_at (by decide) rows556 rfl
theorem part559 : shared.Region MenuPage.config 559 562 0 2498 := region_at (by decide) rows559 rfl
theorem part562 : shared.Region MenuPage.config 562 565 0 2498 := region_at (by decide) rows562 rfl
theorem part565 : shared.Region MenuPage.config 565 568 0 2498 := region_at (by decide) rows565 rfl
theorem part568 : shared.Region MenuPage.config 568 571 0 2498 := region_at (by decide) rows568 rfl
theorem part571 : shared.Region MenuPage.config 571 574 0 2498 := region_at (by decide) rows571 rfl
theorem part574 : shared.Region MenuPage.config 574 577 0 2498 := region_at (by decide) rows574 rfl

theorem to559 : shared.Region MenuPage.config 553 559 0 2498 := part553.rows part556
theorem to562 : shared.Region MenuPage.config 553 562 0 2498 := to559.rows part559
theorem to565 : shared.Region MenuPage.config 553 565 0 2498 := to562.rows part562
theorem to568 : shared.Region MenuPage.config 553 568 0 2498 := to565.rows part565
theorem to571 : shared.Region MenuPage.config 553 571 0 2498 := to568.rows part568
theorem to574 : shared.Region MenuPage.config 553 574 0 2498 := to571.rows part571

/-- All rows of this module. -/
theorem region553 : shared.Region MenuPage.config 553 577 0 2498 := to574.rows part574

end Domino.Motif.TreeChart
