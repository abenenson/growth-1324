module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1133 to 1148 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1133 : rowsAt 1133 2 = true := by decide +kernel
theorem rows1135 : rowsAt 1135 2 = true := by decide +kernel
theorem rows1137 : rowsAt 1137 2 = true := by decide +kernel
theorem rows1139 : rowsAt 1139 2 = true := by decide +kernel
theorem rows1141 : rowsAt 1141 2 = true := by decide +kernel
theorem rows1143 : rowsAt 1143 2 = true := by decide +kernel
theorem rows1145 : rowsAt 1145 2 = true := by decide +kernel
theorem rows1147 : rowsAt 1147 2 = true := by decide +kernel

theorem part1133 : shared.Region MenuPage.config 1133 1135 0 2498 := region_at (by decide) rows1133 rfl
theorem part1135 : shared.Region MenuPage.config 1135 1137 0 2498 := region_at (by decide) rows1135 rfl
theorem part1137 : shared.Region MenuPage.config 1137 1139 0 2498 := region_at (by decide) rows1137 rfl
theorem part1139 : shared.Region MenuPage.config 1139 1141 0 2498 := region_at (by decide) rows1139 rfl
theorem part1141 : shared.Region MenuPage.config 1141 1143 0 2498 := region_at (by decide) rows1141 rfl
theorem part1143 : shared.Region MenuPage.config 1143 1145 0 2498 := region_at (by decide) rows1143 rfl
theorem part1145 : shared.Region MenuPage.config 1145 1147 0 2498 := region_at (by decide) rows1145 rfl
theorem part1147 : shared.Region MenuPage.config 1147 1149 0 2498 := region_at (by decide) rows1147 rfl

theorem to1137 : shared.Region MenuPage.config 1133 1137 0 2498 := part1133.rows part1135
theorem to1139 : shared.Region MenuPage.config 1133 1139 0 2498 := to1137.rows part1137
theorem to1141 : shared.Region MenuPage.config 1133 1141 0 2498 := to1139.rows part1139
theorem to1143 : shared.Region MenuPage.config 1133 1143 0 2498 := to1141.rows part1141
theorem to1145 : shared.Region MenuPage.config 1133 1145 0 2498 := to1143.rows part1143
theorem to1147 : shared.Region MenuPage.config 1133 1147 0 2498 := to1145.rows part1145

/-- All rows of this module. -/
theorem region1133 : shared.Region MenuPage.config 1133 1149 0 2498 := to1147.rows part1147

end Domino.Motif.TreeChart
