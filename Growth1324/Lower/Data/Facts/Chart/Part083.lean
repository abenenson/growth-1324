module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1629 to 1644 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1629 : rowsAt 1629 2 = true := by decide +kernel
theorem rows1631 : rowsAt 1631 2 = true := by decide +kernel
theorem rows1633 : rowsAt 1633 2 = true := by decide +kernel
theorem rows1635 : rowsAt 1635 2 = true := by decide +kernel
theorem rows1637 : rowsAt 1637 2 = true := by decide +kernel
theorem rows1639 : rowsAt 1639 2 = true := by decide +kernel
theorem rows1641 : rowsAt 1641 2 = true := by decide +kernel
theorem rows1643 : rowsAt 1643 2 = true := by decide +kernel

theorem part1629 : shared.Region MenuPage.config 1629 1631 0 2498 := region_at (by decide) rows1629 rfl
theorem part1631 : shared.Region MenuPage.config 1631 1633 0 2498 := region_at (by decide) rows1631 rfl
theorem part1633 : shared.Region MenuPage.config 1633 1635 0 2498 := region_at (by decide) rows1633 rfl
theorem part1635 : shared.Region MenuPage.config 1635 1637 0 2498 := region_at (by decide) rows1635 rfl
theorem part1637 : shared.Region MenuPage.config 1637 1639 0 2498 := region_at (by decide) rows1637 rfl
theorem part1639 : shared.Region MenuPage.config 1639 1641 0 2498 := region_at (by decide) rows1639 rfl
theorem part1641 : shared.Region MenuPage.config 1641 1643 0 2498 := region_at (by decide) rows1641 rfl
theorem part1643 : shared.Region MenuPage.config 1643 1645 0 2498 := region_at (by decide) rows1643 rfl

theorem to1633 : shared.Region MenuPage.config 1629 1633 0 2498 := part1629.rows part1631
theorem to1635 : shared.Region MenuPage.config 1629 1635 0 2498 := to1633.rows part1633
theorem to1637 : shared.Region MenuPage.config 1629 1637 0 2498 := to1635.rows part1635
theorem to1639 : shared.Region MenuPage.config 1629 1639 0 2498 := to1637.rows part1637
theorem to1641 : shared.Region MenuPage.config 1629 1641 0 2498 := to1639.rows part1639
theorem to1643 : shared.Region MenuPage.config 1629 1643 0 2498 := to1641.rows part1641

/-- All rows of this module. -/
theorem region1629 : shared.Region MenuPage.config 1629 1645 0 2498 := to1643.rows part1643

end Domino.Motif.TreeChart
