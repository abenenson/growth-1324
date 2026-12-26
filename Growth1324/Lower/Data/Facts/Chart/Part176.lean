module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3117 to 3132 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3117 : rowsAt 3117 2 = true := by decide +kernel
theorem rows3119 : rowsAt 3119 2 = true := by decide +kernel
theorem rows3121 : rowsAt 3121 2 = true := by decide +kernel
theorem rows3123 : rowsAt 3123 2 = true := by decide +kernel
theorem rows3125 : rowsAt 3125 2 = true := by decide +kernel
theorem rows3127 : rowsAt 3127 2 = true := by decide +kernel
theorem rows3129 : rowsAt 3129 2 = true := by decide +kernel
theorem rows3131 : rowsAt 3131 2 = true := by decide +kernel

theorem part3117 : shared.Region MenuPage.config 3117 3119 0 2498 := region_at (by decide) rows3117 rfl
theorem part3119 : shared.Region MenuPage.config 3119 3121 0 2498 := region_at (by decide) rows3119 rfl
theorem part3121 : shared.Region MenuPage.config 3121 3123 0 2498 := region_at (by decide) rows3121 rfl
theorem part3123 : shared.Region MenuPage.config 3123 3125 0 2498 := region_at (by decide) rows3123 rfl
theorem part3125 : shared.Region MenuPage.config 3125 3127 0 2498 := region_at (by decide) rows3125 rfl
theorem part3127 : shared.Region MenuPage.config 3127 3129 0 2498 := region_at (by decide) rows3127 rfl
theorem part3129 : shared.Region MenuPage.config 3129 3131 0 2498 := region_at (by decide) rows3129 rfl
theorem part3131 : shared.Region MenuPage.config 3131 3133 0 2498 := region_at (by decide) rows3131 rfl

theorem to3121 : shared.Region MenuPage.config 3117 3121 0 2498 := part3117.rows part3119
theorem to3123 : shared.Region MenuPage.config 3117 3123 0 2498 := to3121.rows part3121
theorem to3125 : shared.Region MenuPage.config 3117 3125 0 2498 := to3123.rows part3123
theorem to3127 : shared.Region MenuPage.config 3117 3127 0 2498 := to3125.rows part3125
theorem to3129 : shared.Region MenuPage.config 3117 3129 0 2498 := to3127.rows part3127
theorem to3131 : shared.Region MenuPage.config 3117 3131 0 2498 := to3129.rows part3129

/-- All rows of this module. -/
theorem region3117 : shared.Region MenuPage.config 3117 3133 0 2498 := to3131.rows part3131

end Domino.Motif.TreeChart
