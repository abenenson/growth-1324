module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3181 to 3196 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3181 : rowsAt 3181 2 = true := by decide +kernel
theorem rows3183 : rowsAt 3183 2 = true := by decide +kernel
theorem rows3185 : rowsAt 3185 2 = true := by decide +kernel
theorem rows3187 : rowsAt 3187 2 = true := by decide +kernel
theorem rows3189 : rowsAt 3189 2 = true := by decide +kernel
theorem rows3191 : rowsAt 3191 2 = true := by decide +kernel
theorem rows3193 : rowsAt 3193 2 = true := by decide +kernel
theorem rows3195 : rowsAt 3195 2 = true := by decide +kernel

theorem part3181 : shared.Region MenuPage.config 3181 3183 0 2498 := region_at (by decide) rows3181 rfl
theorem part3183 : shared.Region MenuPage.config 3183 3185 0 2498 := region_at (by decide) rows3183 rfl
theorem part3185 : shared.Region MenuPage.config 3185 3187 0 2498 := region_at (by decide) rows3185 rfl
theorem part3187 : shared.Region MenuPage.config 3187 3189 0 2498 := region_at (by decide) rows3187 rfl
theorem part3189 : shared.Region MenuPage.config 3189 3191 0 2498 := region_at (by decide) rows3189 rfl
theorem part3191 : shared.Region MenuPage.config 3191 3193 0 2498 := region_at (by decide) rows3191 rfl
theorem part3193 : shared.Region MenuPage.config 3193 3195 0 2498 := region_at (by decide) rows3193 rfl
theorem part3195 : shared.Region MenuPage.config 3195 3197 0 2498 := region_at (by decide) rows3195 rfl

theorem to3185 : shared.Region MenuPage.config 3181 3185 0 2498 := part3181.rows part3183
theorem to3187 : shared.Region MenuPage.config 3181 3187 0 2498 := to3185.rows part3185
theorem to3189 : shared.Region MenuPage.config 3181 3189 0 2498 := to3187.rows part3187
theorem to3191 : shared.Region MenuPage.config 3181 3191 0 2498 := to3189.rows part3189
theorem to3193 : shared.Region MenuPage.config 3181 3193 0 2498 := to3191.rows part3191
theorem to3195 : shared.Region MenuPage.config 3181 3195 0 2498 := to3193.rows part3193

/-- All rows of this module. -/
theorem region3181 : shared.Region MenuPage.config 3181 3197 0 2498 := to3195.rows part3195

end Domino.Motif.TreeChart
