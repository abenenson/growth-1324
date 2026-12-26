module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1053 to 1068 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1053 : rowsAt 1053 2 = true := by decide +kernel
theorem rows1055 : rowsAt 1055 2 = true := by decide +kernel
theorem rows1057 : rowsAt 1057 2 = true := by decide +kernel
theorem rows1059 : rowsAt 1059 2 = true := by decide +kernel
theorem rows1061 : rowsAt 1061 2 = true := by decide +kernel
theorem rows1063 : rowsAt 1063 2 = true := by decide +kernel
theorem rows1065 : rowsAt 1065 2 = true := by decide +kernel
theorem rows1067 : rowsAt 1067 2 = true := by decide +kernel

theorem part1053 : shared.Region MenuPage.config 1053 1055 0 2498 := region_at (by decide) rows1053 rfl
theorem part1055 : shared.Region MenuPage.config 1055 1057 0 2498 := region_at (by decide) rows1055 rfl
theorem part1057 : shared.Region MenuPage.config 1057 1059 0 2498 := region_at (by decide) rows1057 rfl
theorem part1059 : shared.Region MenuPage.config 1059 1061 0 2498 := region_at (by decide) rows1059 rfl
theorem part1061 : shared.Region MenuPage.config 1061 1063 0 2498 := region_at (by decide) rows1061 rfl
theorem part1063 : shared.Region MenuPage.config 1063 1065 0 2498 := region_at (by decide) rows1063 rfl
theorem part1065 : shared.Region MenuPage.config 1065 1067 0 2498 := region_at (by decide) rows1065 rfl
theorem part1067 : shared.Region MenuPage.config 1067 1069 0 2498 := region_at (by decide) rows1067 rfl

theorem to1057 : shared.Region MenuPage.config 1053 1057 0 2498 := part1053.rows part1055
theorem to1059 : shared.Region MenuPage.config 1053 1059 0 2498 := to1057.rows part1057
theorem to1061 : shared.Region MenuPage.config 1053 1061 0 2498 := to1059.rows part1059
theorem to1063 : shared.Region MenuPage.config 1053 1063 0 2498 := to1061.rows part1061
theorem to1065 : shared.Region MenuPage.config 1053 1065 0 2498 := to1063.rows part1063
theorem to1067 : shared.Region MenuPage.config 1053 1067 0 2498 := to1065.rows part1065

/-- All rows of this module. -/
theorem region1053 : shared.Region MenuPage.config 1053 1069 0 2498 := to1067.rows part1067

end Domino.Motif.TreeChart
