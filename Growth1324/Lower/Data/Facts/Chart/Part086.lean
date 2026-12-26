module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1677 to 1692 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1677 : rowsAt 1677 2 = true := by decide +kernel
theorem rows1679 : rowsAt 1679 2 = true := by decide +kernel
theorem rows1681 : rowsAt 1681 2 = true := by decide +kernel
theorem rows1683 : rowsAt 1683 2 = true := by decide +kernel
theorem rows1685 : rowsAt 1685 2 = true := by decide +kernel
theorem rows1687 : rowsAt 1687 2 = true := by decide +kernel
theorem rows1689 : rowsAt 1689 2 = true := by decide +kernel
theorem rows1691 : rowsAt 1691 2 = true := by decide +kernel

theorem part1677 : shared.Region MenuPage.config 1677 1679 0 2498 := region_at (by decide) rows1677 rfl
theorem part1679 : shared.Region MenuPage.config 1679 1681 0 2498 := region_at (by decide) rows1679 rfl
theorem part1681 : shared.Region MenuPage.config 1681 1683 0 2498 := region_at (by decide) rows1681 rfl
theorem part1683 : shared.Region MenuPage.config 1683 1685 0 2498 := region_at (by decide) rows1683 rfl
theorem part1685 : shared.Region MenuPage.config 1685 1687 0 2498 := region_at (by decide) rows1685 rfl
theorem part1687 : shared.Region MenuPage.config 1687 1689 0 2498 := region_at (by decide) rows1687 rfl
theorem part1689 : shared.Region MenuPage.config 1689 1691 0 2498 := region_at (by decide) rows1689 rfl
theorem part1691 : shared.Region MenuPage.config 1691 1693 0 2498 := region_at (by decide) rows1691 rfl

theorem to1681 : shared.Region MenuPage.config 1677 1681 0 2498 := part1677.rows part1679
theorem to1683 : shared.Region MenuPage.config 1677 1683 0 2498 := to1681.rows part1681
theorem to1685 : shared.Region MenuPage.config 1677 1685 0 2498 := to1683.rows part1683
theorem to1687 : shared.Region MenuPage.config 1677 1687 0 2498 := to1685.rows part1685
theorem to1689 : shared.Region MenuPage.config 1677 1689 0 2498 := to1687.rows part1687
theorem to1691 : shared.Region MenuPage.config 1677 1691 0 2498 := to1689.rows part1689

/-- All rows of this module. -/
theorem region1677 : shared.Region MenuPage.config 1677 1693 0 2498 := to1691.rows part1691

end Domino.Motif.TreeChart
