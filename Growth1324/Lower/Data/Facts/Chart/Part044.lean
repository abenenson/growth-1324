module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1005 to 1020 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1005 : rowsAt 1005 2 = true := by decide +kernel
theorem rows1007 : rowsAt 1007 2 = true := by decide +kernel
theorem rows1009 : rowsAt 1009 2 = true := by decide +kernel
theorem rows1011 : rowsAt 1011 2 = true := by decide +kernel
theorem rows1013 : rowsAt 1013 2 = true := by decide +kernel
theorem rows1015 : rowsAt 1015 2 = true := by decide +kernel
theorem rows1017 : rowsAt 1017 2 = true := by decide +kernel
theorem rows1019 : rowsAt 1019 2 = true := by decide +kernel

theorem part1005 : shared.Region MenuPage.config 1005 1007 0 2498 := region_at (by decide) rows1005 rfl
theorem part1007 : shared.Region MenuPage.config 1007 1009 0 2498 := region_at (by decide) rows1007 rfl
theorem part1009 : shared.Region MenuPage.config 1009 1011 0 2498 := region_at (by decide) rows1009 rfl
theorem part1011 : shared.Region MenuPage.config 1011 1013 0 2498 := region_at (by decide) rows1011 rfl
theorem part1013 : shared.Region MenuPage.config 1013 1015 0 2498 := region_at (by decide) rows1013 rfl
theorem part1015 : shared.Region MenuPage.config 1015 1017 0 2498 := region_at (by decide) rows1015 rfl
theorem part1017 : shared.Region MenuPage.config 1017 1019 0 2498 := region_at (by decide) rows1017 rfl
theorem part1019 : shared.Region MenuPage.config 1019 1021 0 2498 := region_at (by decide) rows1019 rfl

theorem to1009 : shared.Region MenuPage.config 1005 1009 0 2498 := part1005.rows part1007
theorem to1011 : shared.Region MenuPage.config 1005 1011 0 2498 := to1009.rows part1009
theorem to1013 : shared.Region MenuPage.config 1005 1013 0 2498 := to1011.rows part1011
theorem to1015 : shared.Region MenuPage.config 1005 1015 0 2498 := to1013.rows part1013
theorem to1017 : shared.Region MenuPage.config 1005 1017 0 2498 := to1015.rows part1015
theorem to1019 : shared.Region MenuPage.config 1005 1019 0 2498 := to1017.rows part1017

/-- All rows of this module. -/
theorem region1005 : shared.Region MenuPage.config 1005 1021 0 2498 := to1019.rows part1019

end Domino.Motif.TreeChart
