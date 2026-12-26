module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3037 to 3052 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3037 : rowsAt 3037 2 = true := by decide +kernel
theorem rows3039 : rowsAt 3039 2 = true := by decide +kernel
theorem rows3041 : rowsAt 3041 2 = true := by decide +kernel
theorem rows3043 : rowsAt 3043 2 = true := by decide +kernel
theorem rows3045 : rowsAt 3045 2 = true := by decide +kernel
theorem rows3047 : rowsAt 3047 2 = true := by decide +kernel
theorem rows3049 : rowsAt 3049 2 = true := by decide +kernel
theorem rows3051 : rowsAt 3051 2 = true := by decide +kernel

theorem part3037 : shared.Region MenuPage.config 3037 3039 0 2498 := region_at (by decide) rows3037 rfl
theorem part3039 : shared.Region MenuPage.config 3039 3041 0 2498 := region_at (by decide) rows3039 rfl
theorem part3041 : shared.Region MenuPage.config 3041 3043 0 2498 := region_at (by decide) rows3041 rfl
theorem part3043 : shared.Region MenuPage.config 3043 3045 0 2498 := region_at (by decide) rows3043 rfl
theorem part3045 : shared.Region MenuPage.config 3045 3047 0 2498 := region_at (by decide) rows3045 rfl
theorem part3047 : shared.Region MenuPage.config 3047 3049 0 2498 := region_at (by decide) rows3047 rfl
theorem part3049 : shared.Region MenuPage.config 3049 3051 0 2498 := region_at (by decide) rows3049 rfl
theorem part3051 : shared.Region MenuPage.config 3051 3053 0 2498 := region_at (by decide) rows3051 rfl

theorem to3041 : shared.Region MenuPage.config 3037 3041 0 2498 := part3037.rows part3039
theorem to3043 : shared.Region MenuPage.config 3037 3043 0 2498 := to3041.rows part3041
theorem to3045 : shared.Region MenuPage.config 3037 3045 0 2498 := to3043.rows part3043
theorem to3047 : shared.Region MenuPage.config 3037 3047 0 2498 := to3045.rows part3045
theorem to3049 : shared.Region MenuPage.config 3037 3049 0 2498 := to3047.rows part3047
theorem to3051 : shared.Region MenuPage.config 3037 3051 0 2498 := to3049.rows part3049

/-- All rows of this module. -/
theorem region3037 : shared.Region MenuPage.config 3037 3053 0 2498 := to3051.rows part3051

end Domino.Motif.TreeChart
