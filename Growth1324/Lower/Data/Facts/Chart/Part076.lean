module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1517 to 1532 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1517 : rowsAt 1517 2 = true := by decide +kernel
theorem rows1519 : rowsAt 1519 2 = true := by decide +kernel
theorem rows1521 : rowsAt 1521 2 = true := by decide +kernel
theorem rows1523 : rowsAt 1523 2 = true := by decide +kernel
theorem rows1525 : rowsAt 1525 2 = true := by decide +kernel
theorem rows1527 : rowsAt 1527 2 = true := by decide +kernel
theorem rows1529 : rowsAt 1529 2 = true := by decide +kernel
theorem rows1531 : rowsAt 1531 2 = true := by decide +kernel

theorem part1517 : shared.Region MenuPage.config 1517 1519 0 2498 := region_at (by decide) rows1517 rfl
theorem part1519 : shared.Region MenuPage.config 1519 1521 0 2498 := region_at (by decide) rows1519 rfl
theorem part1521 : shared.Region MenuPage.config 1521 1523 0 2498 := region_at (by decide) rows1521 rfl
theorem part1523 : shared.Region MenuPage.config 1523 1525 0 2498 := region_at (by decide) rows1523 rfl
theorem part1525 : shared.Region MenuPage.config 1525 1527 0 2498 := region_at (by decide) rows1525 rfl
theorem part1527 : shared.Region MenuPage.config 1527 1529 0 2498 := region_at (by decide) rows1527 rfl
theorem part1529 : shared.Region MenuPage.config 1529 1531 0 2498 := region_at (by decide) rows1529 rfl
theorem part1531 : shared.Region MenuPage.config 1531 1533 0 2498 := region_at (by decide) rows1531 rfl

theorem to1521 : shared.Region MenuPage.config 1517 1521 0 2498 := part1517.rows part1519
theorem to1523 : shared.Region MenuPage.config 1517 1523 0 2498 := to1521.rows part1521
theorem to1525 : shared.Region MenuPage.config 1517 1525 0 2498 := to1523.rows part1523
theorem to1527 : shared.Region MenuPage.config 1517 1527 0 2498 := to1525.rows part1525
theorem to1529 : shared.Region MenuPage.config 1517 1529 0 2498 := to1527.rows part1527
theorem to1531 : shared.Region MenuPage.config 1517 1531 0 2498 := to1529.rows part1529

/-- All rows of this module. -/
theorem region1517 : shared.Region MenuPage.config 1517 1533 0 2498 := to1531.rows part1531

end Domino.Motif.TreeChart
