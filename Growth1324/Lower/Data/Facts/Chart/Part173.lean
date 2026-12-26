module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3069 to 3084 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3069 : rowsAt 3069 2 = true := by decide +kernel
theorem rows3071 : rowsAt 3071 2 = true := by decide +kernel
theorem rows3073 : rowsAt 3073 2 = true := by decide +kernel
theorem rows3075 : rowsAt 3075 2 = true := by decide +kernel
theorem rows3077 : rowsAt 3077 2 = true := by decide +kernel
theorem rows3079 : rowsAt 3079 2 = true := by decide +kernel
theorem rows3081 : rowsAt 3081 2 = true := by decide +kernel
theorem rows3083 : rowsAt 3083 2 = true := by decide +kernel

theorem part3069 : shared.Region MenuPage.config 3069 3071 0 2498 := region_at (by decide) rows3069 rfl
theorem part3071 : shared.Region MenuPage.config 3071 3073 0 2498 := region_at (by decide) rows3071 rfl
theorem part3073 : shared.Region MenuPage.config 3073 3075 0 2498 := region_at (by decide) rows3073 rfl
theorem part3075 : shared.Region MenuPage.config 3075 3077 0 2498 := region_at (by decide) rows3075 rfl
theorem part3077 : shared.Region MenuPage.config 3077 3079 0 2498 := region_at (by decide) rows3077 rfl
theorem part3079 : shared.Region MenuPage.config 3079 3081 0 2498 := region_at (by decide) rows3079 rfl
theorem part3081 : shared.Region MenuPage.config 3081 3083 0 2498 := region_at (by decide) rows3081 rfl
theorem part3083 : shared.Region MenuPage.config 3083 3085 0 2498 := region_at (by decide) rows3083 rfl

theorem to3073 : shared.Region MenuPage.config 3069 3073 0 2498 := part3069.rows part3071
theorem to3075 : shared.Region MenuPage.config 3069 3075 0 2498 := to3073.rows part3073
theorem to3077 : shared.Region MenuPage.config 3069 3077 0 2498 := to3075.rows part3075
theorem to3079 : shared.Region MenuPage.config 3069 3079 0 2498 := to3077.rows part3077
theorem to3081 : shared.Region MenuPage.config 3069 3081 0 2498 := to3079.rows part3079
theorem to3083 : shared.Region MenuPage.config 3069 3083 0 2498 := to3081.rows part3081

/-- All rows of this module. -/
theorem region3069 : shared.Region MenuPage.config 3069 3085 0 2498 := to3083.rows part3083

end Domino.Motif.TreeChart
