module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 241 to 264 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows241 : rowsAt 241 3 = true := by decide +kernel
theorem rows244 : rowsAt 244 3 = true := by decide +kernel
theorem rows247 : rowsAt 247 3 = true := by decide +kernel
theorem rows250 : rowsAt 250 3 = true := by decide +kernel
theorem rows253 : rowsAt 253 3 = true := by decide +kernel
theorem rows256 : rowsAt 256 3 = true := by decide +kernel
theorem rows259 : rowsAt 259 3 = true := by decide +kernel
theorem rows262 : rowsAt 262 3 = true := by decide +kernel

theorem part241 : shared.Region MenuPage.config 241 244 0 2498 := region_at (by decide) rows241 rfl
theorem part244 : shared.Region MenuPage.config 244 247 0 2498 := region_at (by decide) rows244 rfl
theorem part247 : shared.Region MenuPage.config 247 250 0 2498 := region_at (by decide) rows247 rfl
theorem part250 : shared.Region MenuPage.config 250 253 0 2498 := region_at (by decide) rows250 rfl
theorem part253 : shared.Region MenuPage.config 253 256 0 2498 := region_at (by decide) rows253 rfl
theorem part256 : shared.Region MenuPage.config 256 259 0 2498 := region_at (by decide) rows256 rfl
theorem part259 : shared.Region MenuPage.config 259 262 0 2498 := region_at (by decide) rows259 rfl
theorem part262 : shared.Region MenuPage.config 262 265 0 2498 := region_at (by decide) rows262 rfl

theorem to247 : shared.Region MenuPage.config 241 247 0 2498 := part241.rows part244
theorem to250 : shared.Region MenuPage.config 241 250 0 2498 := to247.rows part247
theorem to253 : shared.Region MenuPage.config 241 253 0 2498 := to250.rows part250
theorem to256 : shared.Region MenuPage.config 241 256 0 2498 := to253.rows part253
theorem to259 : shared.Region MenuPage.config 241 259 0 2498 := to256.rows part256
theorem to262 : shared.Region MenuPage.config 241 262 0 2498 := to259.rows part259

/-- All rows of this module. -/
theorem region241 : shared.Region MenuPage.config 241 265 0 2498 := to262.rows part262

end Domino.Motif.TreeChart
