module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1789 to 1804 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1789 : rowsAt 1789 2 = true := by decide +kernel
theorem rows1791 : rowsAt 1791 2 = true := by decide +kernel
theorem rows1793 : rowsAt 1793 2 = true := by decide +kernel
theorem rows1795 : rowsAt 1795 2 = true := by decide +kernel
theorem rows1797 : rowsAt 1797 2 = true := by decide +kernel
theorem rows1799 : rowsAt 1799 2 = true := by decide +kernel
theorem rows1801 : rowsAt 1801 2 = true := by decide +kernel
theorem rows1803 : rowsAt 1803 2 = true := by decide +kernel

theorem part1789 : shared.Region MenuPage.config 1789 1791 0 2498 := region_at (by decide) rows1789 rfl
theorem part1791 : shared.Region MenuPage.config 1791 1793 0 2498 := region_at (by decide) rows1791 rfl
theorem part1793 : shared.Region MenuPage.config 1793 1795 0 2498 := region_at (by decide) rows1793 rfl
theorem part1795 : shared.Region MenuPage.config 1795 1797 0 2498 := region_at (by decide) rows1795 rfl
theorem part1797 : shared.Region MenuPage.config 1797 1799 0 2498 := region_at (by decide) rows1797 rfl
theorem part1799 : shared.Region MenuPage.config 1799 1801 0 2498 := region_at (by decide) rows1799 rfl
theorem part1801 : shared.Region MenuPage.config 1801 1803 0 2498 := region_at (by decide) rows1801 rfl
theorem part1803 : shared.Region MenuPage.config 1803 1805 0 2498 := region_at (by decide) rows1803 rfl

theorem to1793 : shared.Region MenuPage.config 1789 1793 0 2498 := part1789.rows part1791
theorem to1795 : shared.Region MenuPage.config 1789 1795 0 2498 := to1793.rows part1793
theorem to1797 : shared.Region MenuPage.config 1789 1797 0 2498 := to1795.rows part1795
theorem to1799 : shared.Region MenuPage.config 1789 1799 0 2498 := to1797.rows part1797
theorem to1801 : shared.Region MenuPage.config 1789 1801 0 2498 := to1799.rows part1799
theorem to1803 : shared.Region MenuPage.config 1789 1803 0 2498 := to1801.rows part1801

/-- All rows of this module. -/
theorem region1789 : shared.Region MenuPage.config 1789 1805 0 2498 := to1803.rows part1803

end Domino.Motif.TreeChart
