module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1101 to 1116 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1101 : rowsAt 1101 2 = true := by decide +kernel
theorem rows1103 : rowsAt 1103 2 = true := by decide +kernel
theorem rows1105 : rowsAt 1105 2 = true := by decide +kernel
theorem rows1107 : rowsAt 1107 2 = true := by decide +kernel
theorem rows1109 : rowsAt 1109 2 = true := by decide +kernel
theorem rows1111 : rowsAt 1111 2 = true := by decide +kernel
theorem rows1113 : rowsAt 1113 2 = true := by decide +kernel
theorem rows1115 : rowsAt 1115 2 = true := by decide +kernel

theorem part1101 : shared.Region MenuPage.config 1101 1103 0 2498 := region_at (by decide) rows1101 rfl
theorem part1103 : shared.Region MenuPage.config 1103 1105 0 2498 := region_at (by decide) rows1103 rfl
theorem part1105 : shared.Region MenuPage.config 1105 1107 0 2498 := region_at (by decide) rows1105 rfl
theorem part1107 : shared.Region MenuPage.config 1107 1109 0 2498 := region_at (by decide) rows1107 rfl
theorem part1109 : shared.Region MenuPage.config 1109 1111 0 2498 := region_at (by decide) rows1109 rfl
theorem part1111 : shared.Region MenuPage.config 1111 1113 0 2498 := region_at (by decide) rows1111 rfl
theorem part1113 : shared.Region MenuPage.config 1113 1115 0 2498 := region_at (by decide) rows1113 rfl
theorem part1115 : shared.Region MenuPage.config 1115 1117 0 2498 := region_at (by decide) rows1115 rfl

theorem to1105 : shared.Region MenuPage.config 1101 1105 0 2498 := part1101.rows part1103
theorem to1107 : shared.Region MenuPage.config 1101 1107 0 2498 := to1105.rows part1105
theorem to1109 : shared.Region MenuPage.config 1101 1109 0 2498 := to1107.rows part1107
theorem to1111 : shared.Region MenuPage.config 1101 1111 0 2498 := to1109.rows part1109
theorem to1113 : shared.Region MenuPage.config 1101 1113 0 2498 := to1111.rows part1111
theorem to1115 : shared.Region MenuPage.config 1101 1115 0 2498 := to1113.rows part1113

/-- All rows of this module. -/
theorem region1101 : shared.Region MenuPage.config 1101 1117 0 2498 := to1115.rows part1115

end Domino.Motif.TreeChart
