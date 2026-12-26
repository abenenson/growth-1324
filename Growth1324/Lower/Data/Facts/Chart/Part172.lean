module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3053 to 3068 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3053 : rowsAt 3053 2 = true := by decide +kernel
theorem rows3055 : rowsAt 3055 2 = true := by decide +kernel
theorem rows3057 : rowsAt 3057 2 = true := by decide +kernel
theorem rows3059 : rowsAt 3059 2 = true := by decide +kernel
theorem rows3061 : rowsAt 3061 2 = true := by decide +kernel
theorem rows3063 : rowsAt 3063 2 = true := by decide +kernel
theorem rows3065 : rowsAt 3065 2 = true := by decide +kernel
theorem rows3067 : rowsAt 3067 2 = true := by decide +kernel

theorem part3053 : shared.Region MenuPage.config 3053 3055 0 2498 := region_at (by decide) rows3053 rfl
theorem part3055 : shared.Region MenuPage.config 3055 3057 0 2498 := region_at (by decide) rows3055 rfl
theorem part3057 : shared.Region MenuPage.config 3057 3059 0 2498 := region_at (by decide) rows3057 rfl
theorem part3059 : shared.Region MenuPage.config 3059 3061 0 2498 := region_at (by decide) rows3059 rfl
theorem part3061 : shared.Region MenuPage.config 3061 3063 0 2498 := region_at (by decide) rows3061 rfl
theorem part3063 : shared.Region MenuPage.config 3063 3065 0 2498 := region_at (by decide) rows3063 rfl
theorem part3065 : shared.Region MenuPage.config 3065 3067 0 2498 := region_at (by decide) rows3065 rfl
theorem part3067 : shared.Region MenuPage.config 3067 3069 0 2498 := region_at (by decide) rows3067 rfl

theorem to3057 : shared.Region MenuPage.config 3053 3057 0 2498 := part3053.rows part3055
theorem to3059 : shared.Region MenuPage.config 3053 3059 0 2498 := to3057.rows part3057
theorem to3061 : shared.Region MenuPage.config 3053 3061 0 2498 := to3059.rows part3059
theorem to3063 : shared.Region MenuPage.config 3053 3063 0 2498 := to3061.rows part3061
theorem to3065 : shared.Region MenuPage.config 3053 3065 0 2498 := to3063.rows part3063
theorem to3067 : shared.Region MenuPage.config 3053 3067 0 2498 := to3065.rows part3065

/-- All rows of this module. -/
theorem region3053 : shared.Region MenuPage.config 3053 3069 0 2498 := to3067.rows part3067

end Domino.Motif.TreeChart
