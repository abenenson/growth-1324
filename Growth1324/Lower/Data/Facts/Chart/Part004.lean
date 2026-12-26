module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 97 to 120 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows97 : rowsAt 97 3 = true := by decide +kernel
theorem rows100 : rowsAt 100 3 = true := by decide +kernel
theorem rows103 : rowsAt 103 3 = true := by decide +kernel
theorem rows106 : rowsAt 106 3 = true := by decide +kernel
theorem rows109 : rowsAt 109 3 = true := by decide +kernel
theorem rows112 : rowsAt 112 3 = true := by decide +kernel
theorem rows115 : rowsAt 115 3 = true := by decide +kernel
theorem rows118 : rowsAt 118 3 = true := by decide +kernel

theorem part97 : shared.Region MenuPage.config 97 100 0 2498 := region_at (by decide) rows97 rfl
theorem part100 : shared.Region MenuPage.config 100 103 0 2498 := region_at (by decide) rows100 rfl
theorem part103 : shared.Region MenuPage.config 103 106 0 2498 := region_at (by decide) rows103 rfl
theorem part106 : shared.Region MenuPage.config 106 109 0 2498 := region_at (by decide) rows106 rfl
theorem part109 : shared.Region MenuPage.config 109 112 0 2498 := region_at (by decide) rows109 rfl
theorem part112 : shared.Region MenuPage.config 112 115 0 2498 := region_at (by decide) rows112 rfl
theorem part115 : shared.Region MenuPage.config 115 118 0 2498 := region_at (by decide) rows115 rfl
theorem part118 : shared.Region MenuPage.config 118 121 0 2498 := region_at (by decide) rows118 rfl

theorem to103 : shared.Region MenuPage.config 97 103 0 2498 := part97.rows part100
theorem to106 : shared.Region MenuPage.config 97 106 0 2498 := to103.rows part103
theorem to109 : shared.Region MenuPage.config 97 109 0 2498 := to106.rows part106
theorem to112 : shared.Region MenuPage.config 97 112 0 2498 := to109.rows part109
theorem to115 : shared.Region MenuPage.config 97 115 0 2498 := to112.rows part112
theorem to118 : shared.Region MenuPage.config 97 118 0 2498 := to115.rows part115

/-- All rows of this module. -/
theorem region97 : shared.Region MenuPage.config 97 121 0 2498 := to118.rows part118

end Domino.Motif.TreeChart
