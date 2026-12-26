module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3133 to 3148 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3133 : rowsAt 3133 2 = true := by decide +kernel
theorem rows3135 : rowsAt 3135 2 = true := by decide +kernel
theorem rows3137 : rowsAt 3137 2 = true := by decide +kernel
theorem rows3139 : rowsAt 3139 2 = true := by decide +kernel
theorem rows3141 : rowsAt 3141 2 = true := by decide +kernel
theorem rows3143 : rowsAt 3143 2 = true := by decide +kernel
theorem rows3145 : rowsAt 3145 2 = true := by decide +kernel
theorem rows3147 : rowsAt 3147 2 = true := by decide +kernel

theorem part3133 : shared.Region MenuPage.config 3133 3135 0 2498 := region_at (by decide) rows3133 rfl
theorem part3135 : shared.Region MenuPage.config 3135 3137 0 2498 := region_at (by decide) rows3135 rfl
theorem part3137 : shared.Region MenuPage.config 3137 3139 0 2498 := region_at (by decide) rows3137 rfl
theorem part3139 : shared.Region MenuPage.config 3139 3141 0 2498 := region_at (by decide) rows3139 rfl
theorem part3141 : shared.Region MenuPage.config 3141 3143 0 2498 := region_at (by decide) rows3141 rfl
theorem part3143 : shared.Region MenuPage.config 3143 3145 0 2498 := region_at (by decide) rows3143 rfl
theorem part3145 : shared.Region MenuPage.config 3145 3147 0 2498 := region_at (by decide) rows3145 rfl
theorem part3147 : shared.Region MenuPage.config 3147 3149 0 2498 := region_at (by decide) rows3147 rfl

theorem to3137 : shared.Region MenuPage.config 3133 3137 0 2498 := part3133.rows part3135
theorem to3139 : shared.Region MenuPage.config 3133 3139 0 2498 := to3137.rows part3137
theorem to3141 : shared.Region MenuPage.config 3133 3141 0 2498 := to3139.rows part3139
theorem to3143 : shared.Region MenuPage.config 3133 3143 0 2498 := to3141.rows part3141
theorem to3145 : shared.Region MenuPage.config 3133 3145 0 2498 := to3143.rows part3143
theorem to3147 : shared.Region MenuPage.config 3133 3147 0 2498 := to3145.rows part3145

/-- All rows of this module. -/
theorem region3133 : shared.Region MenuPage.config 3133 3149 0 2498 := to3147.rows part3147

end Domino.Motif.TreeChart
