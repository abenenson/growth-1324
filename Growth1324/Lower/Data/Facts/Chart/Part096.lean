module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1837 to 1852 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1837 : rowsAt 1837 2 = true := by decide +kernel
theorem rows1839 : rowsAt 1839 2 = true := by decide +kernel
theorem rows1841 : rowsAt 1841 2 = true := by decide +kernel
theorem rows1843 : rowsAt 1843 2 = true := by decide +kernel
theorem rows1845 : rowsAt 1845 2 = true := by decide +kernel
theorem rows1847 : rowsAt 1847 2 = true := by decide +kernel
theorem rows1849 : rowsAt 1849 2 = true := by decide +kernel
theorem rows1851 : rowsAt 1851 2 = true := by decide +kernel

theorem part1837 : shared.Region MenuPage.config 1837 1839 0 2498 := region_at (by decide) rows1837 rfl
theorem part1839 : shared.Region MenuPage.config 1839 1841 0 2498 := region_at (by decide) rows1839 rfl
theorem part1841 : shared.Region MenuPage.config 1841 1843 0 2498 := region_at (by decide) rows1841 rfl
theorem part1843 : shared.Region MenuPage.config 1843 1845 0 2498 := region_at (by decide) rows1843 rfl
theorem part1845 : shared.Region MenuPage.config 1845 1847 0 2498 := region_at (by decide) rows1845 rfl
theorem part1847 : shared.Region MenuPage.config 1847 1849 0 2498 := region_at (by decide) rows1847 rfl
theorem part1849 : shared.Region MenuPage.config 1849 1851 0 2498 := region_at (by decide) rows1849 rfl
theorem part1851 : shared.Region MenuPage.config 1851 1853 0 2498 := region_at (by decide) rows1851 rfl

theorem to1841 : shared.Region MenuPage.config 1837 1841 0 2498 := part1837.rows part1839
theorem to1843 : shared.Region MenuPage.config 1837 1843 0 2498 := to1841.rows part1841
theorem to1845 : shared.Region MenuPage.config 1837 1845 0 2498 := to1843.rows part1843
theorem to1847 : shared.Region MenuPage.config 1837 1847 0 2498 := to1845.rows part1845
theorem to1849 : shared.Region MenuPage.config 1837 1849 0 2498 := to1847.rows part1847
theorem to1851 : shared.Region MenuPage.config 1837 1851 0 2498 := to1849.rows part1849

/-- All rows of this module. -/
theorem region1837 : shared.Region MenuPage.config 1837 1853 0 2498 := to1851.rows part1851

end Domino.Motif.TreeChart
