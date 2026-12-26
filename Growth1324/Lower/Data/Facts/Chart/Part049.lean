module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1085 to 1100 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1085 : rowsAt 1085 2 = true := by decide +kernel
theorem rows1087 : rowsAt 1087 2 = true := by decide +kernel
theorem rows1089 : rowsAt 1089 2 = true := by decide +kernel
theorem rows1091 : rowsAt 1091 2 = true := by decide +kernel
theorem rows1093 : rowsAt 1093 2 = true := by decide +kernel
theorem rows1095 : rowsAt 1095 2 = true := by decide +kernel
theorem rows1097 : rowsAt 1097 2 = true := by decide +kernel
theorem rows1099 : rowsAt 1099 2 = true := by decide +kernel

theorem part1085 : shared.Region MenuPage.config 1085 1087 0 2498 := region_at (by decide) rows1085 rfl
theorem part1087 : shared.Region MenuPage.config 1087 1089 0 2498 := region_at (by decide) rows1087 rfl
theorem part1089 : shared.Region MenuPage.config 1089 1091 0 2498 := region_at (by decide) rows1089 rfl
theorem part1091 : shared.Region MenuPage.config 1091 1093 0 2498 := region_at (by decide) rows1091 rfl
theorem part1093 : shared.Region MenuPage.config 1093 1095 0 2498 := region_at (by decide) rows1093 rfl
theorem part1095 : shared.Region MenuPage.config 1095 1097 0 2498 := region_at (by decide) rows1095 rfl
theorem part1097 : shared.Region MenuPage.config 1097 1099 0 2498 := region_at (by decide) rows1097 rfl
theorem part1099 : shared.Region MenuPage.config 1099 1101 0 2498 := region_at (by decide) rows1099 rfl

theorem to1089 : shared.Region MenuPage.config 1085 1089 0 2498 := part1085.rows part1087
theorem to1091 : shared.Region MenuPage.config 1085 1091 0 2498 := to1089.rows part1089
theorem to1093 : shared.Region MenuPage.config 1085 1093 0 2498 := to1091.rows part1091
theorem to1095 : shared.Region MenuPage.config 1085 1095 0 2498 := to1093.rows part1093
theorem to1097 : shared.Region MenuPage.config 1085 1097 0 2498 := to1095.rows part1095
theorem to1099 : shared.Region MenuPage.config 1085 1099 0 2498 := to1097.rows part1097

/-- All rows of this module. -/
theorem region1085 : shared.Region MenuPage.config 1085 1101 0 2498 := to1099.rows part1099

end Domino.Motif.TreeChart
