module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 193 to 216 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows193 : rowsAt 193 3 = true := by decide +kernel
theorem rows196 : rowsAt 196 3 = true := by decide +kernel
theorem rows199 : rowsAt 199 3 = true := by decide +kernel
theorem rows202 : rowsAt 202 3 = true := by decide +kernel
theorem rows205 : rowsAt 205 3 = true := by decide +kernel
theorem rows208 : rowsAt 208 3 = true := by decide +kernel
theorem rows211 : rowsAt 211 3 = true := by decide +kernel
theorem rows214 : rowsAt 214 3 = true := by decide +kernel

theorem part193 : shared.Region MenuPage.config 193 196 0 2498 := region_at (by decide) rows193 rfl
theorem part196 : shared.Region MenuPage.config 196 199 0 2498 := region_at (by decide) rows196 rfl
theorem part199 : shared.Region MenuPage.config 199 202 0 2498 := region_at (by decide) rows199 rfl
theorem part202 : shared.Region MenuPage.config 202 205 0 2498 := region_at (by decide) rows202 rfl
theorem part205 : shared.Region MenuPage.config 205 208 0 2498 := region_at (by decide) rows205 rfl
theorem part208 : shared.Region MenuPage.config 208 211 0 2498 := region_at (by decide) rows208 rfl
theorem part211 : shared.Region MenuPage.config 211 214 0 2498 := region_at (by decide) rows211 rfl
theorem part214 : shared.Region MenuPage.config 214 217 0 2498 := region_at (by decide) rows214 rfl

theorem to199 : shared.Region MenuPage.config 193 199 0 2498 := part193.rows part196
theorem to202 : shared.Region MenuPage.config 193 202 0 2498 := to199.rows part199
theorem to205 : shared.Region MenuPage.config 193 205 0 2498 := to202.rows part202
theorem to208 : shared.Region MenuPage.config 193 208 0 2498 := to205.rows part205
theorem to211 : shared.Region MenuPage.config 193 211 0 2498 := to208.rows part208
theorem to214 : shared.Region MenuPage.config 193 214 0 2498 := to211.rows part211

/-- All rows of this module. -/
theorem region193 : shared.Region MenuPage.config 193 217 0 2498 := to214.rows part214

end Domino.Motif.TreeChart
