module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3197 to 3212 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3197 : rowsAt 3197 2 = true := by decide +kernel
theorem rows3199 : rowsAt 3199 2 = true := by decide +kernel
theorem rows3201 : rowsAt 3201 2 = true := by decide +kernel
theorem rows3203 : rowsAt 3203 2 = true := by decide +kernel
theorem rows3205 : rowsAt 3205 2 = true := by decide +kernel
theorem rows3207 : rowsAt 3207 2 = true := by decide +kernel
theorem rows3209 : rowsAt 3209 2 = true := by decide +kernel
theorem rows3211 : rowsAt 3211 2 = true := by decide +kernel

theorem part3197 : shared.Region MenuPage.config 3197 3199 0 2498 := region_at (by decide) rows3197 rfl
theorem part3199 : shared.Region MenuPage.config 3199 3201 0 2498 := region_at (by decide) rows3199 rfl
theorem part3201 : shared.Region MenuPage.config 3201 3203 0 2498 := region_at (by decide) rows3201 rfl
theorem part3203 : shared.Region MenuPage.config 3203 3205 0 2498 := region_at (by decide) rows3203 rfl
theorem part3205 : shared.Region MenuPage.config 3205 3207 0 2498 := region_at (by decide) rows3205 rfl
theorem part3207 : shared.Region MenuPage.config 3207 3209 0 2498 := region_at (by decide) rows3207 rfl
theorem part3209 : shared.Region MenuPage.config 3209 3211 0 2498 := region_at (by decide) rows3209 rfl
theorem part3211 : shared.Region MenuPage.config 3211 3213 0 2498 := region_at (by decide) rows3211 rfl

theorem to3201 : shared.Region MenuPage.config 3197 3201 0 2498 := part3197.rows part3199
theorem to3203 : shared.Region MenuPage.config 3197 3203 0 2498 := to3201.rows part3201
theorem to3205 : shared.Region MenuPage.config 3197 3205 0 2498 := to3203.rows part3203
theorem to3207 : shared.Region MenuPage.config 3197 3207 0 2498 := to3205.rows part3205
theorem to3209 : shared.Region MenuPage.config 3197 3209 0 2498 := to3207.rows part3207
theorem to3211 : shared.Region MenuPage.config 3197 3211 0 2498 := to3209.rows part3209

/-- All rows of this module. -/
theorem region3197 : shared.Region MenuPage.config 3197 3213 0 2498 := to3211.rows part3211

end Domino.Motif.TreeChart
