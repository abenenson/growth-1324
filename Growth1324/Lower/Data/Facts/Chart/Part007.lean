module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 169 to 192 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows169 : rowsAt 169 3 = true := by decide +kernel
theorem rows172 : rowsAt 172 3 = true := by decide +kernel
theorem rows175 : rowsAt 175 3 = true := by decide +kernel
theorem rows178 : rowsAt 178 3 = true := by decide +kernel
theorem rows181 : rowsAt 181 3 = true := by decide +kernel
theorem rows184 : rowsAt 184 3 = true := by decide +kernel
theorem rows187 : rowsAt 187 3 = true := by decide +kernel
theorem rows190 : rowsAt 190 3 = true := by decide +kernel

theorem part169 : shared.Region MenuPage.config 169 172 0 2498 := region_at (by decide) rows169 rfl
theorem part172 : shared.Region MenuPage.config 172 175 0 2498 := region_at (by decide) rows172 rfl
theorem part175 : shared.Region MenuPage.config 175 178 0 2498 := region_at (by decide) rows175 rfl
theorem part178 : shared.Region MenuPage.config 178 181 0 2498 := region_at (by decide) rows178 rfl
theorem part181 : shared.Region MenuPage.config 181 184 0 2498 := region_at (by decide) rows181 rfl
theorem part184 : shared.Region MenuPage.config 184 187 0 2498 := region_at (by decide) rows184 rfl
theorem part187 : shared.Region MenuPage.config 187 190 0 2498 := region_at (by decide) rows187 rfl
theorem part190 : shared.Region MenuPage.config 190 193 0 2498 := region_at (by decide) rows190 rfl

theorem to175 : shared.Region MenuPage.config 169 175 0 2498 := part169.rows part172
theorem to178 : shared.Region MenuPage.config 169 178 0 2498 := to175.rows part175
theorem to181 : shared.Region MenuPage.config 169 181 0 2498 := to178.rows part178
theorem to184 : shared.Region MenuPage.config 169 184 0 2498 := to181.rows part181
theorem to187 : shared.Region MenuPage.config 169 187 0 2498 := to184.rows part184
theorem to190 : shared.Region MenuPage.config 169 190 0 2498 := to187.rows part187

/-- All rows of this module. -/
theorem region169 : shared.Region MenuPage.config 169 193 0 2498 := to190.rows part190

end Domino.Motif.TreeChart
