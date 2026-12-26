module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1661 to 1676 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1661 : rowsAt 1661 2 = true := by decide +kernel
theorem rows1663 : rowsAt 1663 2 = true := by decide +kernel
theorem rows1665 : rowsAt 1665 2 = true := by decide +kernel
theorem rows1667 : rowsAt 1667 2 = true := by decide +kernel
theorem rows1669 : rowsAt 1669 2 = true := by decide +kernel
theorem rows1671 : rowsAt 1671 2 = true := by decide +kernel
theorem rows1673 : rowsAt 1673 2 = true := by decide +kernel
theorem rows1675 : rowsAt 1675 2 = true := by decide +kernel

theorem part1661 : shared.Region MenuPage.config 1661 1663 0 2498 := region_at (by decide) rows1661 rfl
theorem part1663 : shared.Region MenuPage.config 1663 1665 0 2498 := region_at (by decide) rows1663 rfl
theorem part1665 : shared.Region MenuPage.config 1665 1667 0 2498 := region_at (by decide) rows1665 rfl
theorem part1667 : shared.Region MenuPage.config 1667 1669 0 2498 := region_at (by decide) rows1667 rfl
theorem part1669 : shared.Region MenuPage.config 1669 1671 0 2498 := region_at (by decide) rows1669 rfl
theorem part1671 : shared.Region MenuPage.config 1671 1673 0 2498 := region_at (by decide) rows1671 rfl
theorem part1673 : shared.Region MenuPage.config 1673 1675 0 2498 := region_at (by decide) rows1673 rfl
theorem part1675 : shared.Region MenuPage.config 1675 1677 0 2498 := region_at (by decide) rows1675 rfl

theorem to1665 : shared.Region MenuPage.config 1661 1665 0 2498 := part1661.rows part1663
theorem to1667 : shared.Region MenuPage.config 1661 1667 0 2498 := to1665.rows part1665
theorem to1669 : shared.Region MenuPage.config 1661 1669 0 2498 := to1667.rows part1667
theorem to1671 : shared.Region MenuPage.config 1661 1671 0 2498 := to1669.rows part1669
theorem to1673 : shared.Region MenuPage.config 1661 1673 0 2498 := to1671.rows part1671
theorem to1675 : shared.Region MenuPage.config 1661 1675 0 2498 := to1673.rows part1673

/-- All rows of this module. -/
theorem region1661 : shared.Region MenuPage.config 1661 1677 0 2498 := to1675.rows part1675

end Domino.Motif.TreeChart
