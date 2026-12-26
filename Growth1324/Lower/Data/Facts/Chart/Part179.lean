module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3165 to 3180 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3165 : rowsAt 3165 2 = true := by decide +kernel
theorem rows3167 : rowsAt 3167 2 = true := by decide +kernel
theorem rows3169 : rowsAt 3169 2 = true := by decide +kernel
theorem rows3171 : rowsAt 3171 2 = true := by decide +kernel
theorem rows3173 : rowsAt 3173 2 = true := by decide +kernel
theorem rows3175 : rowsAt 3175 2 = true := by decide +kernel
theorem rows3177 : rowsAt 3177 2 = true := by decide +kernel
theorem rows3179 : rowsAt 3179 2 = true := by decide +kernel

theorem part3165 : shared.Region MenuPage.config 3165 3167 0 2498 := region_at (by decide) rows3165 rfl
theorem part3167 : shared.Region MenuPage.config 3167 3169 0 2498 := region_at (by decide) rows3167 rfl
theorem part3169 : shared.Region MenuPage.config 3169 3171 0 2498 := region_at (by decide) rows3169 rfl
theorem part3171 : shared.Region MenuPage.config 3171 3173 0 2498 := region_at (by decide) rows3171 rfl
theorem part3173 : shared.Region MenuPage.config 3173 3175 0 2498 := region_at (by decide) rows3173 rfl
theorem part3175 : shared.Region MenuPage.config 3175 3177 0 2498 := region_at (by decide) rows3175 rfl
theorem part3177 : shared.Region MenuPage.config 3177 3179 0 2498 := region_at (by decide) rows3177 rfl
theorem part3179 : shared.Region MenuPage.config 3179 3181 0 2498 := region_at (by decide) rows3179 rfl

theorem to3169 : shared.Region MenuPage.config 3165 3169 0 2498 := part3165.rows part3167
theorem to3171 : shared.Region MenuPage.config 3165 3171 0 2498 := to3169.rows part3169
theorem to3173 : shared.Region MenuPage.config 3165 3173 0 2498 := to3171.rows part3171
theorem to3175 : shared.Region MenuPage.config 3165 3175 0 2498 := to3173.rows part3173
theorem to3177 : shared.Region MenuPage.config 3165 3177 0 2498 := to3175.rows part3175
theorem to3179 : shared.Region MenuPage.config 3165 3179 0 2498 := to3177.rows part3177

/-- All rows of this module. -/
theorem region3165 : shared.Region MenuPage.config 3165 3181 0 2498 := to3179.rows part3179

end Domino.Motif.TreeChart
