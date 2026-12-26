module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1821 to 1836 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1821 : rowsAt 1821 2 = true := by decide +kernel
theorem rows1823 : rowsAt 1823 2 = true := by decide +kernel
theorem rows1825 : rowsAt 1825 2 = true := by decide +kernel
theorem rows1827 : rowsAt 1827 2 = true := by decide +kernel
theorem rows1829 : rowsAt 1829 2 = true := by decide +kernel
theorem rows1831 : rowsAt 1831 2 = true := by decide +kernel
theorem rows1833 : rowsAt 1833 2 = true := by decide +kernel
theorem rows1835 : rowsAt 1835 2 = true := by decide +kernel

theorem part1821 : shared.Region MenuPage.config 1821 1823 0 2498 := region_at (by decide) rows1821 rfl
theorem part1823 : shared.Region MenuPage.config 1823 1825 0 2498 := region_at (by decide) rows1823 rfl
theorem part1825 : shared.Region MenuPage.config 1825 1827 0 2498 := region_at (by decide) rows1825 rfl
theorem part1827 : shared.Region MenuPage.config 1827 1829 0 2498 := region_at (by decide) rows1827 rfl
theorem part1829 : shared.Region MenuPage.config 1829 1831 0 2498 := region_at (by decide) rows1829 rfl
theorem part1831 : shared.Region MenuPage.config 1831 1833 0 2498 := region_at (by decide) rows1831 rfl
theorem part1833 : shared.Region MenuPage.config 1833 1835 0 2498 := region_at (by decide) rows1833 rfl
theorem part1835 : shared.Region MenuPage.config 1835 1837 0 2498 := region_at (by decide) rows1835 rfl

theorem to1825 : shared.Region MenuPage.config 1821 1825 0 2498 := part1821.rows part1823
theorem to1827 : shared.Region MenuPage.config 1821 1827 0 2498 := to1825.rows part1825
theorem to1829 : shared.Region MenuPage.config 1821 1829 0 2498 := to1827.rows part1827
theorem to1831 : shared.Region MenuPage.config 1821 1831 0 2498 := to1829.rows part1829
theorem to1833 : shared.Region MenuPage.config 1821 1833 0 2498 := to1831.rows part1831
theorem to1835 : shared.Region MenuPage.config 1821 1835 0 2498 := to1833.rows part1833

/-- All rows of this module. -/
theorem region1821 : shared.Region MenuPage.config 1821 1837 0 2498 := to1835.rows part1835

end Domino.Motif.TreeChart
