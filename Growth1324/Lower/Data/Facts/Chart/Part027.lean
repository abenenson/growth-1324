module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 649 to 672 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows649 : rowsAt 649 3 = true := by decide +kernel
theorem rows652 : rowsAt 652 3 = true := by decide +kernel
theorem rows655 : rowsAt 655 3 = true := by decide +kernel
theorem rows658 : rowsAt 658 3 = true := by decide +kernel
theorem rows661 : rowsAt 661 3 = true := by decide +kernel
theorem rows664 : rowsAt 664 3 = true := by decide +kernel
theorem rows667 : rowsAt 667 3 = true := by decide +kernel
theorem rows670 : rowsAt 670 3 = true := by decide +kernel

theorem part649 : shared.Region MenuPage.config 649 652 0 2498 := region_at (by decide) rows649 rfl
theorem part652 : shared.Region MenuPage.config 652 655 0 2498 := region_at (by decide) rows652 rfl
theorem part655 : shared.Region MenuPage.config 655 658 0 2498 := region_at (by decide) rows655 rfl
theorem part658 : shared.Region MenuPage.config 658 661 0 2498 := region_at (by decide) rows658 rfl
theorem part661 : shared.Region MenuPage.config 661 664 0 2498 := region_at (by decide) rows661 rfl
theorem part664 : shared.Region MenuPage.config 664 667 0 2498 := region_at (by decide) rows664 rfl
theorem part667 : shared.Region MenuPage.config 667 670 0 2498 := region_at (by decide) rows667 rfl
theorem part670 : shared.Region MenuPage.config 670 673 0 2498 := region_at (by decide) rows670 rfl

theorem to655 : shared.Region MenuPage.config 649 655 0 2498 := part649.rows part652
theorem to658 : shared.Region MenuPage.config 649 658 0 2498 := to655.rows part655
theorem to661 : shared.Region MenuPage.config 649 661 0 2498 := to658.rows part658
theorem to664 : shared.Region MenuPage.config 649 664 0 2498 := to661.rows part661
theorem to667 : shared.Region MenuPage.config 649 667 0 2498 := to664.rows part664
theorem to670 : shared.Region MenuPage.config 649 670 0 2498 := to667.rows part667

/-- All rows of this module. -/
theorem region649 : shared.Region MenuPage.config 649 673 0 2498 := to670.rows part670

end Domino.Motif.TreeChart
