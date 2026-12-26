module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1853 to 1868 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1853 : rowsAt 1853 2 = true := by decide +kernel
theorem rows1855 : rowsAt 1855 2 = true := by decide +kernel
theorem rows1857 : rowsAt 1857 2 = true := by decide +kernel
theorem rows1859 : rowsAt 1859 2 = true := by decide +kernel
theorem rows1861 : rowsAt 1861 2 = true := by decide +kernel
theorem rows1863 : rowsAt 1863 2 = true := by decide +kernel
theorem rows1865 : rowsAt 1865 2 = true := by decide +kernel
theorem rows1867 : rowsAt 1867 2 = true := by decide +kernel

theorem part1853 : shared.Region MenuPage.config 1853 1855 0 2498 := region_at (by decide) rows1853 rfl
theorem part1855 : shared.Region MenuPage.config 1855 1857 0 2498 := region_at (by decide) rows1855 rfl
theorem part1857 : shared.Region MenuPage.config 1857 1859 0 2498 := region_at (by decide) rows1857 rfl
theorem part1859 : shared.Region MenuPage.config 1859 1861 0 2498 := region_at (by decide) rows1859 rfl
theorem part1861 : shared.Region MenuPage.config 1861 1863 0 2498 := region_at (by decide) rows1861 rfl
theorem part1863 : shared.Region MenuPage.config 1863 1865 0 2498 := region_at (by decide) rows1863 rfl
theorem part1865 : shared.Region MenuPage.config 1865 1867 0 2498 := region_at (by decide) rows1865 rfl
theorem part1867 : shared.Region MenuPage.config 1867 1869 0 2498 := region_at (by decide) rows1867 rfl

theorem to1857 : shared.Region MenuPage.config 1853 1857 0 2498 := part1853.rows part1855
theorem to1859 : shared.Region MenuPage.config 1853 1859 0 2498 := to1857.rows part1857
theorem to1861 : shared.Region MenuPage.config 1853 1861 0 2498 := to1859.rows part1859
theorem to1863 : shared.Region MenuPage.config 1853 1863 0 2498 := to1861.rows part1861
theorem to1865 : shared.Region MenuPage.config 1853 1865 0 2498 := to1863.rows part1863
theorem to1867 : shared.Region MenuPage.config 1853 1867 0 2498 := to1865.rows part1865

/-- All rows of this module. -/
theorem region1853 : shared.Region MenuPage.config 1853 1869 0 2498 := to1867.rows part1867

end Domino.Motif.TreeChart
