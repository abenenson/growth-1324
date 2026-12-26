module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 769 to 792 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows769 : rowsAt 769 3 = true := by decide +kernel
theorem rows772 : rowsAt 772 3 = true := by decide +kernel
theorem rows775 : rowsAt 775 3 = true := by decide +kernel
theorem rows778 : rowsAt 778 3 = true := by decide +kernel
theorem rows781 : rowsAt 781 3 = true := by decide +kernel
theorem rows784 : rowsAt 784 3 = true := by decide +kernel
theorem rows787 : rowsAt 787 3 = true := by decide +kernel
theorem rows790 : rowsAt 790 3 = true := by decide +kernel

theorem part769 : shared.Region MenuPage.config 769 772 0 2498 := region_at (by decide) rows769 rfl
theorem part772 : shared.Region MenuPage.config 772 775 0 2498 := region_at (by decide) rows772 rfl
theorem part775 : shared.Region MenuPage.config 775 778 0 2498 := region_at (by decide) rows775 rfl
theorem part778 : shared.Region MenuPage.config 778 781 0 2498 := region_at (by decide) rows778 rfl
theorem part781 : shared.Region MenuPage.config 781 784 0 2498 := region_at (by decide) rows781 rfl
theorem part784 : shared.Region MenuPage.config 784 787 0 2498 := region_at (by decide) rows784 rfl
theorem part787 : shared.Region MenuPage.config 787 790 0 2498 := region_at (by decide) rows787 rfl
theorem part790 : shared.Region MenuPage.config 790 793 0 2498 := region_at (by decide) rows790 rfl

theorem to775 : shared.Region MenuPage.config 769 775 0 2498 := part769.rows part772
theorem to778 : shared.Region MenuPage.config 769 778 0 2498 := to775.rows part775
theorem to781 : shared.Region MenuPage.config 769 781 0 2498 := to778.rows part778
theorem to784 : shared.Region MenuPage.config 769 784 0 2498 := to781.rows part781
theorem to787 : shared.Region MenuPage.config 769 787 0 2498 := to784.rows part784
theorem to790 : shared.Region MenuPage.config 769 790 0 2498 := to787.rows part787

/-- All rows of this module. -/
theorem region769 : shared.Region MenuPage.config 769 793 0 2498 := to790.rows part790

end Domino.Motif.TreeChart
