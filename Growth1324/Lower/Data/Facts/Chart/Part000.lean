module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1 to 24 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1 : rowsAt 1 3 = true := by decide +kernel
theorem rows4 : rowsAt 4 3 = true := by decide +kernel
theorem rows7 : rowsAt 7 3 = true := by decide +kernel
theorem rows10 : rowsAt 10 3 = true := by decide +kernel
theorem rows13 : rowsAt 13 3 = true := by decide +kernel
theorem rows16 : rowsAt 16 3 = true := by decide +kernel
theorem rows19 : rowsAt 19 3 = true := by decide +kernel
theorem rows22 : rowsAt 22 3 = true := by decide +kernel

theorem part1 : shared.Region MenuPage.config 1 4 0 2498 := region_at (by decide) rows1 rfl
theorem part4 : shared.Region MenuPage.config 4 7 0 2498 := region_at (by decide) rows4 rfl
theorem part7 : shared.Region MenuPage.config 7 10 0 2498 := region_at (by decide) rows7 rfl
theorem part10 : shared.Region MenuPage.config 10 13 0 2498 := region_at (by decide) rows10 rfl
theorem part13 : shared.Region MenuPage.config 13 16 0 2498 := region_at (by decide) rows13 rfl
theorem part16 : shared.Region MenuPage.config 16 19 0 2498 := region_at (by decide) rows16 rfl
theorem part19 : shared.Region MenuPage.config 19 22 0 2498 := region_at (by decide) rows19 rfl
theorem part22 : shared.Region MenuPage.config 22 25 0 2498 := region_at (by decide) rows22 rfl

theorem to7 : shared.Region MenuPage.config 1 7 0 2498 := part1.rows part4
theorem to10 : shared.Region MenuPage.config 1 10 0 2498 := to7.rows part7
theorem to13 : shared.Region MenuPage.config 1 13 0 2498 := to10.rows part10
theorem to16 : shared.Region MenuPage.config 1 16 0 2498 := to13.rows part13
theorem to19 : shared.Region MenuPage.config 1 19 0 2498 := to16.rows part16
theorem to22 : shared.Region MenuPage.config 1 22 0 2498 := to19.rows part19

/-- All rows of this module. -/
theorem region1 : shared.Region MenuPage.config 1 25 0 2498 := to22.rows part22

end Domino.Motif.TreeChart
