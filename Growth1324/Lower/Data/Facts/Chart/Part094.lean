module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1805 to 1820 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1805 : rowsAt 1805 2 = true := by decide +kernel
theorem rows1807 : rowsAt 1807 2 = true := by decide +kernel
theorem rows1809 : rowsAt 1809 2 = true := by decide +kernel
theorem rows1811 : rowsAt 1811 2 = true := by decide +kernel
theorem rows1813 : rowsAt 1813 2 = true := by decide +kernel
theorem rows1815 : rowsAt 1815 2 = true := by decide +kernel
theorem rows1817 : rowsAt 1817 2 = true := by decide +kernel
theorem rows1819 : rowsAt 1819 2 = true := by decide +kernel

theorem part1805 : shared.Region MenuPage.config 1805 1807 0 2498 := region_at (by decide) rows1805 rfl
theorem part1807 : shared.Region MenuPage.config 1807 1809 0 2498 := region_at (by decide) rows1807 rfl
theorem part1809 : shared.Region MenuPage.config 1809 1811 0 2498 := region_at (by decide) rows1809 rfl
theorem part1811 : shared.Region MenuPage.config 1811 1813 0 2498 := region_at (by decide) rows1811 rfl
theorem part1813 : shared.Region MenuPage.config 1813 1815 0 2498 := region_at (by decide) rows1813 rfl
theorem part1815 : shared.Region MenuPage.config 1815 1817 0 2498 := region_at (by decide) rows1815 rfl
theorem part1817 : shared.Region MenuPage.config 1817 1819 0 2498 := region_at (by decide) rows1817 rfl
theorem part1819 : shared.Region MenuPage.config 1819 1821 0 2498 := region_at (by decide) rows1819 rfl

theorem to1809 : shared.Region MenuPage.config 1805 1809 0 2498 := part1805.rows part1807
theorem to1811 : shared.Region MenuPage.config 1805 1811 0 2498 := to1809.rows part1809
theorem to1813 : shared.Region MenuPage.config 1805 1813 0 2498 := to1811.rows part1811
theorem to1815 : shared.Region MenuPage.config 1805 1815 0 2498 := to1813.rows part1813
theorem to1817 : shared.Region MenuPage.config 1805 1817 0 2498 := to1815.rows part1815
theorem to1819 : shared.Region MenuPage.config 1805 1819 0 2498 := to1817.rows part1817

/-- All rows of this module. -/
theorem region1805 : shared.Region MenuPage.config 1805 1821 0 2498 := to1819.rows part1819

end Domino.Motif.TreeChart
