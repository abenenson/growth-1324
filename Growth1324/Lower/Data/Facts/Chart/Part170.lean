module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 3021 to 3036 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows3021 : rowsAt 3021 2 = true := by decide +kernel
theorem rows3023 : rowsAt 3023 2 = true := by decide +kernel
theorem rows3025 : rowsAt 3025 2 = true := by decide +kernel
theorem rows3027 : rowsAt 3027 2 = true := by decide +kernel
theorem rows3029 : rowsAt 3029 2 = true := by decide +kernel
theorem rows3031 : rowsAt 3031 2 = true := by decide +kernel
theorem rows3033 : rowsAt 3033 2 = true := by decide +kernel
theorem rows3035 : rowsAt 3035 2 = true := by decide +kernel

theorem part3021 : shared.Region MenuPage.config 3021 3023 0 2498 := region_at (by decide) rows3021 rfl
theorem part3023 : shared.Region MenuPage.config 3023 3025 0 2498 := region_at (by decide) rows3023 rfl
theorem part3025 : shared.Region MenuPage.config 3025 3027 0 2498 := region_at (by decide) rows3025 rfl
theorem part3027 : shared.Region MenuPage.config 3027 3029 0 2498 := region_at (by decide) rows3027 rfl
theorem part3029 : shared.Region MenuPage.config 3029 3031 0 2498 := region_at (by decide) rows3029 rfl
theorem part3031 : shared.Region MenuPage.config 3031 3033 0 2498 := region_at (by decide) rows3031 rfl
theorem part3033 : shared.Region MenuPage.config 3033 3035 0 2498 := region_at (by decide) rows3033 rfl
theorem part3035 : shared.Region MenuPage.config 3035 3037 0 2498 := region_at (by decide) rows3035 rfl

theorem to3025 : shared.Region MenuPage.config 3021 3025 0 2498 := part3021.rows part3023
theorem to3027 : shared.Region MenuPage.config 3021 3027 0 2498 := to3025.rows part3025
theorem to3029 : shared.Region MenuPage.config 3021 3029 0 2498 := to3027.rows part3027
theorem to3031 : shared.Region MenuPage.config 3021 3031 0 2498 := to3029.rows part3029
theorem to3033 : shared.Region MenuPage.config 3021 3033 0 2498 := to3031.rows part3031
theorem to3035 : shared.Region MenuPage.config 3021 3035 0 2498 := to3033.rows part3033

/-- All rows of this module. -/
theorem region3021 : shared.Region MenuPage.config 3021 3037 0 2498 := to3035.rows part3035

end Domino.Motif.TreeChart
