module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1613 to 1628 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1613 : rowsAt 1613 2 = true := by decide +kernel
theorem rows1615 : rowsAt 1615 2 = true := by decide +kernel
theorem rows1617 : rowsAt 1617 2 = true := by decide +kernel
theorem rows1619 : rowsAt 1619 2 = true := by decide +kernel
theorem rows1621 : rowsAt 1621 2 = true := by decide +kernel
theorem rows1623 : rowsAt 1623 2 = true := by decide +kernel
theorem rows1625 : rowsAt 1625 2 = true := by decide +kernel
theorem rows1627 : rowsAt 1627 2 = true := by decide +kernel

theorem part1613 : shared.Region MenuPage.config 1613 1615 0 2498 := region_at (by decide) rows1613 rfl
theorem part1615 : shared.Region MenuPage.config 1615 1617 0 2498 := region_at (by decide) rows1615 rfl
theorem part1617 : shared.Region MenuPage.config 1617 1619 0 2498 := region_at (by decide) rows1617 rfl
theorem part1619 : shared.Region MenuPage.config 1619 1621 0 2498 := region_at (by decide) rows1619 rfl
theorem part1621 : shared.Region MenuPage.config 1621 1623 0 2498 := region_at (by decide) rows1621 rfl
theorem part1623 : shared.Region MenuPage.config 1623 1625 0 2498 := region_at (by decide) rows1623 rfl
theorem part1625 : shared.Region MenuPage.config 1625 1627 0 2498 := region_at (by decide) rows1625 rfl
theorem part1627 : shared.Region MenuPage.config 1627 1629 0 2498 := region_at (by decide) rows1627 rfl

theorem to1617 : shared.Region MenuPage.config 1613 1617 0 2498 := part1613.rows part1615
theorem to1619 : shared.Region MenuPage.config 1613 1619 0 2498 := to1617.rows part1617
theorem to1621 : shared.Region MenuPage.config 1613 1621 0 2498 := to1619.rows part1619
theorem to1623 : shared.Region MenuPage.config 1613 1623 0 2498 := to1621.rows part1621
theorem to1625 : shared.Region MenuPage.config 1613 1625 0 2498 := to1623.rows part1623
theorem to1627 : shared.Region MenuPage.config 1613 1627 0 2498 := to1625.rows part1625

/-- All rows of this module. -/
theorem region1613 : shared.Region MenuPage.config 1613 1629 0 2498 := to1627.rows part1627

end Domino.Motif.TreeChart
