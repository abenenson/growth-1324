module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3149 to 3164 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3149 : rowsAt 3149 2 = true := by decide +kernel
theorem rows3151 : rowsAt 3151 2 = true := by decide +kernel
theorem rows3153 : rowsAt 3153 2 = true := by decide +kernel
theorem rows3155 : rowsAt 3155 2 = true := by decide +kernel
theorem rows3157 : rowsAt 3157 2 = true := by decide +kernel
theorem rows3159 : rowsAt 3159 2 = true := by decide +kernel
theorem rows3161 : rowsAt 3161 2 = true := by decide +kernel
theorem rows3163 : rowsAt 3163 2 = true := by decide +kernel

theorem part3149 : shared.Region MenuPage.config 3149 3151 0 2498 := region_at (by decide) rows3149 rfl
theorem part3151 : shared.Region MenuPage.config 3151 3153 0 2498 := region_at (by decide) rows3151 rfl
theorem part3153 : shared.Region MenuPage.config 3153 3155 0 2498 := region_at (by decide) rows3153 rfl
theorem part3155 : shared.Region MenuPage.config 3155 3157 0 2498 := region_at (by decide) rows3155 rfl
theorem part3157 : shared.Region MenuPage.config 3157 3159 0 2498 := region_at (by decide) rows3157 rfl
theorem part3159 : shared.Region MenuPage.config 3159 3161 0 2498 := region_at (by decide) rows3159 rfl
theorem part3161 : shared.Region MenuPage.config 3161 3163 0 2498 := region_at (by decide) rows3161 rfl
theorem part3163 : shared.Region MenuPage.config 3163 3165 0 2498 := region_at (by decide) rows3163 rfl

theorem to3153 : shared.Region MenuPage.config 3149 3153 0 2498 := part3149.rows part3151
theorem to3155 : shared.Region MenuPage.config 3149 3155 0 2498 := to3153.rows part3153
theorem to3157 : shared.Region MenuPage.config 3149 3157 0 2498 := to3155.rows part3155
theorem to3159 : shared.Region MenuPage.config 3149 3159 0 2498 := to3157.rows part3157
theorem to3161 : shared.Region MenuPage.config 3149 3161 0 2498 := to3159.rows part3159
theorem to3163 : shared.Region MenuPage.config 3149 3163 0 2498 := to3161.rows part3161

/-- All rows of this module. -/
theorem region3149 : shared.Region MenuPage.config 3149 3165 0 2498 := to3163.rows part3163

end Domino.Motif.TreeChart
