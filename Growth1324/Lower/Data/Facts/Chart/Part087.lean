module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1693 to 1708 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1693 : rowsAt 1693 2 = true := by decide +kernel
theorem rows1695 : rowsAt 1695 2 = true := by decide +kernel
theorem rows1697 : rowsAt 1697 2 = true := by decide +kernel
theorem rows1699 : rowsAt 1699 2 = true := by decide +kernel
theorem rows1701 : rowsAt 1701 2 = true := by decide +kernel
theorem rows1703 : rowsAt 1703 2 = true := by decide +kernel
theorem rows1705 : rowsAt 1705 2 = true := by decide +kernel
theorem rows1707 : rowsAt 1707 2 = true := by decide +kernel

theorem part1693 : shared.Region MenuPage.config 1693 1695 0 2498 := region_at (by decide) rows1693 rfl
theorem part1695 : shared.Region MenuPage.config 1695 1697 0 2498 := region_at (by decide) rows1695 rfl
theorem part1697 : shared.Region MenuPage.config 1697 1699 0 2498 := region_at (by decide) rows1697 rfl
theorem part1699 : shared.Region MenuPage.config 1699 1701 0 2498 := region_at (by decide) rows1699 rfl
theorem part1701 : shared.Region MenuPage.config 1701 1703 0 2498 := region_at (by decide) rows1701 rfl
theorem part1703 : shared.Region MenuPage.config 1703 1705 0 2498 := region_at (by decide) rows1703 rfl
theorem part1705 : shared.Region MenuPage.config 1705 1707 0 2498 := region_at (by decide) rows1705 rfl
theorem part1707 : shared.Region MenuPage.config 1707 1709 0 2498 := region_at (by decide) rows1707 rfl

theorem to1697 : shared.Region MenuPage.config 1693 1697 0 2498 := part1693.rows part1695
theorem to1699 : shared.Region MenuPage.config 1693 1699 0 2498 := to1697.rows part1697
theorem to1701 : shared.Region MenuPage.config 1693 1701 0 2498 := to1699.rows part1699
theorem to1703 : shared.Region MenuPage.config 1693 1703 0 2498 := to1701.rows part1701
theorem to1705 : shared.Region MenuPage.config 1693 1705 0 2498 := to1703.rows part1703
theorem to1707 : shared.Region MenuPage.config 1693 1707 0 2498 := to1705.rows part1705

/-- All rows of this module. -/
theorem region1693 : shared.Region MenuPage.config 1693 1709 0 2498 := to1707.rows part1707

end Domino.Motif.TreeChart
