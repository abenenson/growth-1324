module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3101 to 3116 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3101 : rowsAt 3101 2 = true := by decide +kernel
theorem rows3103 : rowsAt 3103 2 = true := by decide +kernel
theorem rows3105 : rowsAt 3105 2 = true := by decide +kernel
theorem rows3107 : rowsAt 3107 2 = true := by decide +kernel
theorem rows3109 : rowsAt 3109 2 = true := by decide +kernel
theorem rows3111 : rowsAt 3111 2 = true := by decide +kernel
theorem rows3113 : rowsAt 3113 2 = true := by decide +kernel
theorem rows3115 : rowsAt 3115 2 = true := by decide +kernel

theorem part3101 : shared.Region MenuPage.config 3101 3103 0 2498 := region_at (by decide) rows3101 rfl
theorem part3103 : shared.Region MenuPage.config 3103 3105 0 2498 := region_at (by decide) rows3103 rfl
theorem part3105 : shared.Region MenuPage.config 3105 3107 0 2498 := region_at (by decide) rows3105 rfl
theorem part3107 : shared.Region MenuPage.config 3107 3109 0 2498 := region_at (by decide) rows3107 rfl
theorem part3109 : shared.Region MenuPage.config 3109 3111 0 2498 := region_at (by decide) rows3109 rfl
theorem part3111 : shared.Region MenuPage.config 3111 3113 0 2498 := region_at (by decide) rows3111 rfl
theorem part3113 : shared.Region MenuPage.config 3113 3115 0 2498 := region_at (by decide) rows3113 rfl
theorem part3115 : shared.Region MenuPage.config 3115 3117 0 2498 := region_at (by decide) rows3115 rfl

theorem to3105 : shared.Region MenuPage.config 3101 3105 0 2498 := part3101.rows part3103
theorem to3107 : shared.Region MenuPage.config 3101 3107 0 2498 := to3105.rows part3105
theorem to3109 : shared.Region MenuPage.config 3101 3109 0 2498 := to3107.rows part3107
theorem to3111 : shared.Region MenuPage.config 3101 3111 0 2498 := to3109.rows part3109
theorem to3113 : shared.Region MenuPage.config 3101 3113 0 2498 := to3111.rows part3111
theorem to3115 : shared.Region MenuPage.config 3101 3115 0 2498 := to3113.rows part3113

/-- All rows of this module. -/
theorem region3101 : shared.Region MenuPage.config 3101 3117 0 2498 := to3115.rows part3115

end Domino.Motif.TreeChart
