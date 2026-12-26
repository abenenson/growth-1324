module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 721 to 744 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows721 : rowsAt 721 3 = true := by decide +kernel
theorem rows724 : rowsAt 724 3 = true := by decide +kernel
theorem rows727 : rowsAt 727 3 = true := by decide +kernel
theorem rows730 : rowsAt 730 3 = true := by decide +kernel
theorem rows733 : rowsAt 733 3 = true := by decide +kernel
theorem rows736 : rowsAt 736 3 = true := by decide +kernel
theorem rows739 : rowsAt 739 3 = true := by decide +kernel
theorem rows742 : rowsAt 742 3 = true := by decide +kernel

theorem part721 : shared.Region MenuPage.config 721 724 0 2498 := region_at (by decide) rows721 rfl
theorem part724 : shared.Region MenuPage.config 724 727 0 2498 := region_at (by decide) rows724 rfl
theorem part727 : shared.Region MenuPage.config 727 730 0 2498 := region_at (by decide) rows727 rfl
theorem part730 : shared.Region MenuPage.config 730 733 0 2498 := region_at (by decide) rows730 rfl
theorem part733 : shared.Region MenuPage.config 733 736 0 2498 := region_at (by decide) rows733 rfl
theorem part736 : shared.Region MenuPage.config 736 739 0 2498 := region_at (by decide) rows736 rfl
theorem part739 : shared.Region MenuPage.config 739 742 0 2498 := region_at (by decide) rows739 rfl
theorem part742 : shared.Region MenuPage.config 742 745 0 2498 := region_at (by decide) rows742 rfl

theorem to727 : shared.Region MenuPage.config 721 727 0 2498 := part721.rows part724
theorem to730 : shared.Region MenuPage.config 721 730 0 2498 := to727.rows part727
theorem to733 : shared.Region MenuPage.config 721 733 0 2498 := to730.rows part730
theorem to736 : shared.Region MenuPage.config 721 736 0 2498 := to733.rows part733
theorem to739 : shared.Region MenuPage.config 721 739 0 2498 := to736.rows part736
theorem to742 : shared.Region MenuPage.config 721 742 0 2498 := to739.rows part739

/-- All rows of this module. -/
theorem region721 : shared.Region MenuPage.config 721 745 0 2498 := to742.rows part742

end Domino.Motif.TreeChart
