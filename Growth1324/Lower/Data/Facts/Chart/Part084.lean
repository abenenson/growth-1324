module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1645 to 1660 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1645 : rowsAt 1645 2 = true := by decide +kernel
theorem rows1647 : rowsAt 1647 2 = true := by decide +kernel
theorem rows1649 : rowsAt 1649 2 = true := by decide +kernel
theorem rows1651 : rowsAt 1651 2 = true := by decide +kernel
theorem rows1653 : rowsAt 1653 2 = true := by decide +kernel
theorem rows1655 : rowsAt 1655 2 = true := by decide +kernel
theorem rows1657 : rowsAt 1657 2 = true := by decide +kernel
theorem rows1659 : rowsAt 1659 2 = true := by decide +kernel

theorem part1645 : shared.Region MenuPage.config 1645 1647 0 2498 := region_at (by decide) rows1645 rfl
theorem part1647 : shared.Region MenuPage.config 1647 1649 0 2498 := region_at (by decide) rows1647 rfl
theorem part1649 : shared.Region MenuPage.config 1649 1651 0 2498 := region_at (by decide) rows1649 rfl
theorem part1651 : shared.Region MenuPage.config 1651 1653 0 2498 := region_at (by decide) rows1651 rfl
theorem part1653 : shared.Region MenuPage.config 1653 1655 0 2498 := region_at (by decide) rows1653 rfl
theorem part1655 : shared.Region MenuPage.config 1655 1657 0 2498 := region_at (by decide) rows1655 rfl
theorem part1657 : shared.Region MenuPage.config 1657 1659 0 2498 := region_at (by decide) rows1657 rfl
theorem part1659 : shared.Region MenuPage.config 1659 1661 0 2498 := region_at (by decide) rows1659 rfl

theorem to1649 : shared.Region MenuPage.config 1645 1649 0 2498 := part1645.rows part1647
theorem to1651 : shared.Region MenuPage.config 1645 1651 0 2498 := to1649.rows part1649
theorem to1653 : shared.Region MenuPage.config 1645 1653 0 2498 := to1651.rows part1651
theorem to1655 : shared.Region MenuPage.config 1645 1655 0 2498 := to1653.rows part1653
theorem to1657 : shared.Region MenuPage.config 1645 1657 0 2498 := to1655.rows part1655
theorem to1659 : shared.Region MenuPage.config 1645 1659 0 2498 := to1657.rows part1657

/-- All rows of this module. -/
theorem region1645 : shared.Region MenuPage.config 1645 1661 0 2498 := to1659.rows part1659

end Domino.Motif.TreeChart
