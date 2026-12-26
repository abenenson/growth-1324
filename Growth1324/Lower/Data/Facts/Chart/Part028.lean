module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 673 to 696 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows673 : rowsAt 673 3 = true := by decide +kernel
theorem rows676 : rowsAt 676 3 = true := by decide +kernel
theorem rows679 : rowsAt 679 3 = true := by decide +kernel
theorem rows682 : rowsAt 682 3 = true := by decide +kernel
theorem rows685 : rowsAt 685 3 = true := by decide +kernel
theorem rows688 : rowsAt 688 3 = true := by decide +kernel
theorem rows691 : rowsAt 691 3 = true := by decide +kernel
theorem rows694 : rowsAt 694 3 = true := by decide +kernel

theorem part673 : shared.Region MenuPage.config 673 676 0 2498 := region_at (by decide) rows673 rfl
theorem part676 : shared.Region MenuPage.config 676 679 0 2498 := region_at (by decide) rows676 rfl
theorem part679 : shared.Region MenuPage.config 679 682 0 2498 := region_at (by decide) rows679 rfl
theorem part682 : shared.Region MenuPage.config 682 685 0 2498 := region_at (by decide) rows682 rfl
theorem part685 : shared.Region MenuPage.config 685 688 0 2498 := region_at (by decide) rows685 rfl
theorem part688 : shared.Region MenuPage.config 688 691 0 2498 := region_at (by decide) rows688 rfl
theorem part691 : shared.Region MenuPage.config 691 694 0 2498 := region_at (by decide) rows691 rfl
theorem part694 : shared.Region MenuPage.config 694 697 0 2498 := region_at (by decide) rows694 rfl

theorem to679 : shared.Region MenuPage.config 673 679 0 2498 := part673.rows part676
theorem to682 : shared.Region MenuPage.config 673 682 0 2498 := to679.rows part679
theorem to685 : shared.Region MenuPage.config 673 685 0 2498 := to682.rows part682
theorem to688 : shared.Region MenuPage.config 673 688 0 2498 := to685.rows part685
theorem to691 : shared.Region MenuPage.config 673 691 0 2498 := to688.rows part688
theorem to694 : shared.Region MenuPage.config 673 694 0 2498 := to691.rows part691

/-- All rows of this module. -/
theorem region673 : shared.Region MenuPage.config 673 697 0 2498 := to694.rows part694

end Domino.Motif.TreeChart
