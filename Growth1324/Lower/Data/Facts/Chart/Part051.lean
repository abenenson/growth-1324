module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1117 to 1132 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1117 : rowsAt 1117 2 = true := by decide +kernel
theorem rows1119 : rowsAt 1119 2 = true := by decide +kernel
theorem rows1121 : rowsAt 1121 2 = true := by decide +kernel
theorem rows1123 : rowsAt 1123 2 = true := by decide +kernel
theorem rows1125 : rowsAt 1125 2 = true := by decide +kernel
theorem rows1127 : rowsAt 1127 2 = true := by decide +kernel
theorem rows1129 : rowsAt 1129 2 = true := by decide +kernel
theorem rows1131 : rowsAt 1131 2 = true := by decide +kernel

theorem part1117 : shared.Region MenuPage.config 1117 1119 0 2498 := region_at (by decide) rows1117 rfl
theorem part1119 : shared.Region MenuPage.config 1119 1121 0 2498 := region_at (by decide) rows1119 rfl
theorem part1121 : shared.Region MenuPage.config 1121 1123 0 2498 := region_at (by decide) rows1121 rfl
theorem part1123 : shared.Region MenuPage.config 1123 1125 0 2498 := region_at (by decide) rows1123 rfl
theorem part1125 : shared.Region MenuPage.config 1125 1127 0 2498 := region_at (by decide) rows1125 rfl
theorem part1127 : shared.Region MenuPage.config 1127 1129 0 2498 := region_at (by decide) rows1127 rfl
theorem part1129 : shared.Region MenuPage.config 1129 1131 0 2498 := region_at (by decide) rows1129 rfl
theorem part1131 : shared.Region MenuPage.config 1131 1133 0 2498 := region_at (by decide) rows1131 rfl

theorem to1121 : shared.Region MenuPage.config 1117 1121 0 2498 := part1117.rows part1119
theorem to1123 : shared.Region MenuPage.config 1117 1123 0 2498 := to1121.rows part1121
theorem to1125 : shared.Region MenuPage.config 1117 1125 0 2498 := to1123.rows part1123
theorem to1127 : shared.Region MenuPage.config 1117 1127 0 2498 := to1125.rows part1125
theorem to1129 : shared.Region MenuPage.config 1117 1129 0 2498 := to1127.rows part1127
theorem to1131 : shared.Region MenuPage.config 1117 1131 0 2498 := to1129.rows part1129

/-- All rows of this module. -/
theorem region1117 : shared.Region MenuPage.config 1117 1133 0 2498 := to1131.rows part1131

end Domino.Motif.TreeChart
