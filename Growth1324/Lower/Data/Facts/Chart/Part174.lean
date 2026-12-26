module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3085 to 3100 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3085 : rowsAt 3085 2 = true := by decide +kernel
theorem rows3087 : rowsAt 3087 2 = true := by decide +kernel
theorem rows3089 : rowsAt 3089 2 = true := by decide +kernel
theorem rows3091 : rowsAt 3091 2 = true := by decide +kernel
theorem rows3093 : rowsAt 3093 2 = true := by decide +kernel
theorem rows3095 : rowsAt 3095 2 = true := by decide +kernel
theorem rows3097 : rowsAt 3097 2 = true := by decide +kernel
theorem rows3099 : rowsAt 3099 2 = true := by decide +kernel

theorem part3085 : shared.Region MenuPage.config 3085 3087 0 2498 := region_at (by decide) rows3085 rfl
theorem part3087 : shared.Region MenuPage.config 3087 3089 0 2498 := region_at (by decide) rows3087 rfl
theorem part3089 : shared.Region MenuPage.config 3089 3091 0 2498 := region_at (by decide) rows3089 rfl
theorem part3091 : shared.Region MenuPage.config 3091 3093 0 2498 := region_at (by decide) rows3091 rfl
theorem part3093 : shared.Region MenuPage.config 3093 3095 0 2498 := region_at (by decide) rows3093 rfl
theorem part3095 : shared.Region MenuPage.config 3095 3097 0 2498 := region_at (by decide) rows3095 rfl
theorem part3097 : shared.Region MenuPage.config 3097 3099 0 2498 := region_at (by decide) rows3097 rfl
theorem part3099 : shared.Region MenuPage.config 3099 3101 0 2498 := region_at (by decide) rows3099 rfl

theorem to3089 : shared.Region MenuPage.config 3085 3089 0 2498 := part3085.rows part3087
theorem to3091 : shared.Region MenuPage.config 3085 3091 0 2498 := to3089.rows part3089
theorem to3093 : shared.Region MenuPage.config 3085 3093 0 2498 := to3091.rows part3091
theorem to3095 : shared.Region MenuPage.config 3085 3095 0 2498 := to3093.rows part3093
theorem to3097 : shared.Region MenuPage.config 3085 3097 0 2498 := to3095.rows part3095
theorem to3099 : shared.Region MenuPage.config 3085 3099 0 2498 := to3097.rows part3097

/-- All rows of this module. -/
theorem region3085 : shared.Region MenuPage.config 3085 3101 0 2498 := to3099.rows part3099

end Domino.Motif.TreeChart
