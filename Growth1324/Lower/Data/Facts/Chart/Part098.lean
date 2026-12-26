module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1869 to 1884 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1869 : rowsAt 1869 2 = true := by decide +kernel
theorem rows1871 : rowsAt 1871 2 = true := by decide +kernel
theorem rows1873 : rowsAt 1873 2 = true := by decide +kernel
theorem rows1875 : rowsAt 1875 2 = true := by decide +kernel
theorem rows1877 : rowsAt 1877 2 = true := by decide +kernel
theorem rows1879 : rowsAt 1879 2 = true := by decide +kernel
theorem rows1881 : rowsAt 1881 2 = true := by decide +kernel
theorem rows1883 : rowsAt 1883 2 = true := by decide +kernel

theorem part1869 : shared.Region MenuPage.config 1869 1871 0 2498 := region_at (by decide) rows1869 rfl
theorem part1871 : shared.Region MenuPage.config 1871 1873 0 2498 := region_at (by decide) rows1871 rfl
theorem part1873 : shared.Region MenuPage.config 1873 1875 0 2498 := region_at (by decide) rows1873 rfl
theorem part1875 : shared.Region MenuPage.config 1875 1877 0 2498 := region_at (by decide) rows1875 rfl
theorem part1877 : shared.Region MenuPage.config 1877 1879 0 2498 := region_at (by decide) rows1877 rfl
theorem part1879 : shared.Region MenuPage.config 1879 1881 0 2498 := region_at (by decide) rows1879 rfl
theorem part1881 : shared.Region MenuPage.config 1881 1883 0 2498 := region_at (by decide) rows1881 rfl
theorem part1883 : shared.Region MenuPage.config 1883 1885 0 2498 := region_at (by decide) rows1883 rfl

theorem to1873 : shared.Region MenuPage.config 1869 1873 0 2498 := part1869.rows part1871
theorem to1875 : shared.Region MenuPage.config 1869 1875 0 2498 := to1873.rows part1873
theorem to1877 : shared.Region MenuPage.config 1869 1877 0 2498 := to1875.rows part1875
theorem to1879 : shared.Region MenuPage.config 1869 1879 0 2498 := to1877.rows part1877
theorem to1881 : shared.Region MenuPage.config 1869 1881 0 2498 := to1879.rows part1879
theorem to1883 : shared.Region MenuPage.config 1869 1883 0 2498 := to1881.rows part1881

/-- All rows of this module. -/
theorem region1869 : shared.Region MenuPage.config 1869 1885 0 2498 := to1883.rows part1883

end Domino.Motif.TreeChart
