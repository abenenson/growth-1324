module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 25 to 48 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows25 : rowsAt 25 3 = true := by decide +kernel
theorem rows28 : rowsAt 28 3 = true := by decide +kernel
theorem rows31 : rowsAt 31 3 = true := by decide +kernel
theorem rows34 : rowsAt 34 3 = true := by decide +kernel
theorem rows37 : rowsAt 37 3 = true := by decide +kernel
theorem rows40 : rowsAt 40 3 = true := by decide +kernel
theorem rows43 : rowsAt 43 3 = true := by decide +kernel
theorem rows46 : rowsAt 46 3 = true := by decide +kernel

theorem part25 : shared.Region MenuPage.config 25 28 0 2498 := region_at (by decide) rows25 rfl
theorem part28 : shared.Region MenuPage.config 28 31 0 2498 := region_at (by decide) rows28 rfl
theorem part31 : shared.Region MenuPage.config 31 34 0 2498 := region_at (by decide) rows31 rfl
theorem part34 : shared.Region MenuPage.config 34 37 0 2498 := region_at (by decide) rows34 rfl
theorem part37 : shared.Region MenuPage.config 37 40 0 2498 := region_at (by decide) rows37 rfl
theorem part40 : shared.Region MenuPage.config 40 43 0 2498 := region_at (by decide) rows40 rfl
theorem part43 : shared.Region MenuPage.config 43 46 0 2498 := region_at (by decide) rows43 rfl
theorem part46 : shared.Region MenuPage.config 46 49 0 2498 := region_at (by decide) rows46 rfl

theorem to31 : shared.Region MenuPage.config 25 31 0 2498 := part25.rows part28
theorem to34 : shared.Region MenuPage.config 25 34 0 2498 := to31.rows part31
theorem to37 : shared.Region MenuPage.config 25 37 0 2498 := to34.rows part34
theorem to40 : shared.Region MenuPage.config 25 40 0 2498 := to37.rows part37
theorem to43 : shared.Region MenuPage.config 25 43 0 2498 := to40.rows part40
theorem to46 : shared.Region MenuPage.config 25 46 0 2498 := to43.rows part43

/-- All rows of this module. -/
theorem region25 : shared.Region MenuPage.config 25 49 0 2498 := to46.rows part46

end Domino.Motif.TreeChart
