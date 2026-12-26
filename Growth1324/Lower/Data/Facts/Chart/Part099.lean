module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1885 to 1900 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1885 : rowsAt 1885 2 = true := by decide +kernel
theorem rows1887 : rowsAt 1887 2 = true := by decide +kernel
theorem rows1889 : rowsAt 1889 2 = true := by decide +kernel
theorem rows1891 : rowsAt 1891 2 = true := by decide +kernel
theorem rows1893 : rowsAt 1893 2 = true := by decide +kernel
theorem rows1895 : rowsAt 1895 2 = true := by decide +kernel
theorem rows1897 : rowsAt 1897 2 = true := by decide +kernel
theorem rows1899 : rowsAt 1899 2 = true := by decide +kernel

theorem part1885 : shared.Region MenuPage.config 1885 1887 0 2498 := region_at (by decide) rows1885 rfl
theorem part1887 : shared.Region MenuPage.config 1887 1889 0 2498 := region_at (by decide) rows1887 rfl
theorem part1889 : shared.Region MenuPage.config 1889 1891 0 2498 := region_at (by decide) rows1889 rfl
theorem part1891 : shared.Region MenuPage.config 1891 1893 0 2498 := region_at (by decide) rows1891 rfl
theorem part1893 : shared.Region MenuPage.config 1893 1895 0 2498 := region_at (by decide) rows1893 rfl
theorem part1895 : shared.Region MenuPage.config 1895 1897 0 2498 := region_at (by decide) rows1895 rfl
theorem part1897 : shared.Region MenuPage.config 1897 1899 0 2498 := region_at (by decide) rows1897 rfl
theorem part1899 : shared.Region MenuPage.config 1899 1901 0 2498 := region_at (by decide) rows1899 rfl

theorem to1889 : shared.Region MenuPage.config 1885 1889 0 2498 := part1885.rows part1887
theorem to1891 : shared.Region MenuPage.config 1885 1891 0 2498 := to1889.rows part1889
theorem to1893 : shared.Region MenuPage.config 1885 1893 0 2498 := to1891.rows part1891
theorem to1895 : shared.Region MenuPage.config 1885 1895 0 2498 := to1893.rows part1893
theorem to1897 : shared.Region MenuPage.config 1885 1897 0 2498 := to1895.rows part1895
theorem to1899 : shared.Region MenuPage.config 1885 1899 0 2498 := to1897.rows part1897

/-- All rows of this module. -/
theorem region1885 : shared.Region MenuPage.config 1885 1901 0 2498 := to1899.rows part1899

end Domino.Motif.TreeChart
