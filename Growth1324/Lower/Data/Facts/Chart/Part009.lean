module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 217 to 240 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows217 : rowsAt 217 3 = true := by decide +kernel
theorem rows220 : rowsAt 220 3 = true := by decide +kernel
theorem rows223 : rowsAt 223 3 = true := by decide +kernel
theorem rows226 : rowsAt 226 3 = true := by decide +kernel
theorem rows229 : rowsAt 229 3 = true := by decide +kernel
theorem rows232 : rowsAt 232 3 = true := by decide +kernel
theorem rows235 : rowsAt 235 3 = true := by decide +kernel
theorem rows238 : rowsAt 238 3 = true := by decide +kernel

theorem part217 : shared.Region MenuPage.config 217 220 0 2498 := region_at (by decide) rows217 rfl
theorem part220 : shared.Region MenuPage.config 220 223 0 2498 := region_at (by decide) rows220 rfl
theorem part223 : shared.Region MenuPage.config 223 226 0 2498 := region_at (by decide) rows223 rfl
theorem part226 : shared.Region MenuPage.config 226 229 0 2498 := region_at (by decide) rows226 rfl
theorem part229 : shared.Region MenuPage.config 229 232 0 2498 := region_at (by decide) rows229 rfl
theorem part232 : shared.Region MenuPage.config 232 235 0 2498 := region_at (by decide) rows232 rfl
theorem part235 : shared.Region MenuPage.config 235 238 0 2498 := region_at (by decide) rows235 rfl
theorem part238 : shared.Region MenuPage.config 238 241 0 2498 := region_at (by decide) rows238 rfl

theorem to223 : shared.Region MenuPage.config 217 223 0 2498 := part217.rows part220
theorem to226 : shared.Region MenuPage.config 217 226 0 2498 := to223.rows part223
theorem to229 : shared.Region MenuPage.config 217 229 0 2498 := to226.rows part226
theorem to232 : shared.Region MenuPage.config 217 232 0 2498 := to229.rows part229
theorem to235 : shared.Region MenuPage.config 217 235 0 2498 := to232.rows part232
theorem to238 : shared.Region MenuPage.config 217 238 0 2498 := to235.rows part235

/-- All rows of this module. -/
theorem region217 : shared.Region MenuPage.config 217 241 0 2498 := to238.rows part238

end Domino.Motif.TreeChart
