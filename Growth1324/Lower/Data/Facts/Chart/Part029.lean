module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 697 to 720 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows697 : rowsAt 697 3 = true := by decide +kernel
theorem rows700 : rowsAt 700 3 = true := by decide +kernel
theorem rows703 : rowsAt 703 3 = true := by decide +kernel
theorem rows706 : rowsAt 706 3 = true := by decide +kernel
theorem rows709 : rowsAt 709 3 = true := by decide +kernel
theorem rows712 : rowsAt 712 3 = true := by decide +kernel
theorem rows715 : rowsAt 715 3 = true := by decide +kernel
theorem rows718 : rowsAt 718 3 = true := by decide +kernel

theorem part697 : shared.Region MenuPage.config 697 700 0 2498 := region_at (by decide) rows697 rfl
theorem part700 : shared.Region MenuPage.config 700 703 0 2498 := region_at (by decide) rows700 rfl
theorem part703 : shared.Region MenuPage.config 703 706 0 2498 := region_at (by decide) rows703 rfl
theorem part706 : shared.Region MenuPage.config 706 709 0 2498 := region_at (by decide) rows706 rfl
theorem part709 : shared.Region MenuPage.config 709 712 0 2498 := region_at (by decide) rows709 rfl
theorem part712 : shared.Region MenuPage.config 712 715 0 2498 := region_at (by decide) rows712 rfl
theorem part715 : shared.Region MenuPage.config 715 718 0 2498 := region_at (by decide) rows715 rfl
theorem part718 : shared.Region MenuPage.config 718 721 0 2498 := region_at (by decide) rows718 rfl

theorem to703 : shared.Region MenuPage.config 697 703 0 2498 := part697.rows part700
theorem to706 : shared.Region MenuPage.config 697 706 0 2498 := to703.rows part703
theorem to709 : shared.Region MenuPage.config 697 709 0 2498 := to706.rows part706
theorem to712 : shared.Region MenuPage.config 697 712 0 2498 := to709.rows part709
theorem to715 : shared.Region MenuPage.config 697 715 0 2498 := to712.rows part712
theorem to718 : shared.Region MenuPage.config 697 718 0 2498 := to715.rows part715

/-- All rows of this module. -/
theorem region697 : shared.Region MenuPage.config 697 721 0 2498 := to718.rows part718

end Domino.Motif.TreeChart
