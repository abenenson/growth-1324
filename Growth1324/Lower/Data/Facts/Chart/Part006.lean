module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 145 to 168 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows145 : rowsAt 145 3 = true := by decide +kernel
theorem rows148 : rowsAt 148 3 = true := by decide +kernel
theorem rows151 : rowsAt 151 3 = true := by decide +kernel
theorem rows154 : rowsAt 154 3 = true := by decide +kernel
theorem rows157 : rowsAt 157 3 = true := by decide +kernel
theorem rows160 : rowsAt 160 3 = true := by decide +kernel
theorem rows163 : rowsAt 163 3 = true := by decide +kernel
theorem rows166 : rowsAt 166 3 = true := by decide +kernel

theorem part145 : shared.Region MenuPage.config 145 148 0 2498 := region_at (by decide) rows145 rfl
theorem part148 : shared.Region MenuPage.config 148 151 0 2498 := region_at (by decide) rows148 rfl
theorem part151 : shared.Region MenuPage.config 151 154 0 2498 := region_at (by decide) rows151 rfl
theorem part154 : shared.Region MenuPage.config 154 157 0 2498 := region_at (by decide) rows154 rfl
theorem part157 : shared.Region MenuPage.config 157 160 0 2498 := region_at (by decide) rows157 rfl
theorem part160 : shared.Region MenuPage.config 160 163 0 2498 := region_at (by decide) rows160 rfl
theorem part163 : shared.Region MenuPage.config 163 166 0 2498 := region_at (by decide) rows163 rfl
theorem part166 : shared.Region MenuPage.config 166 169 0 2498 := region_at (by decide) rows166 rfl

theorem to151 : shared.Region MenuPage.config 145 151 0 2498 := part145.rows part148
theorem to154 : shared.Region MenuPage.config 145 154 0 2498 := to151.rows part151
theorem to157 : shared.Region MenuPage.config 145 157 0 2498 := to154.rows part154
theorem to160 : shared.Region MenuPage.config 145 160 0 2498 := to157.rows part157
theorem to163 : shared.Region MenuPage.config 145 163 0 2498 := to160.rows part160
theorem to166 : shared.Region MenuPage.config 145 166 0 2498 := to163.rows part163

/-- All rows of this module. -/
theorem region145 : shared.Region MenuPage.config 145 169 0 2498 := to166.rows part166

end Domino.Motif.TreeChart
