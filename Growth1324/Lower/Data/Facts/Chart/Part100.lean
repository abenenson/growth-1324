module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1901 to 1916 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1901 : rowsAt 1901 2 = true := by decide +kernel
theorem rows1903 : rowsAt 1903 2 = true := by decide +kernel
theorem rows1905 : rowsAt 1905 2 = true := by decide +kernel
theorem rows1907 : rowsAt 1907 2 = true := by decide +kernel
theorem rows1909 : rowsAt 1909 2 = true := by decide +kernel
theorem rows1911 : rowsAt 1911 2 = true := by decide +kernel
theorem rows1913 : rowsAt 1913 2 = true := by decide +kernel
theorem rows1915 : rowsAt 1915 2 = true := by decide +kernel

theorem part1901 : shared.Region MenuPage.config 1901 1903 0 2498 := region_at (by decide) rows1901 rfl
theorem part1903 : shared.Region MenuPage.config 1903 1905 0 2498 := region_at (by decide) rows1903 rfl
theorem part1905 : shared.Region MenuPage.config 1905 1907 0 2498 := region_at (by decide) rows1905 rfl
theorem part1907 : shared.Region MenuPage.config 1907 1909 0 2498 := region_at (by decide) rows1907 rfl
theorem part1909 : shared.Region MenuPage.config 1909 1911 0 2498 := region_at (by decide) rows1909 rfl
theorem part1911 : shared.Region MenuPage.config 1911 1913 0 2498 := region_at (by decide) rows1911 rfl
theorem part1913 : shared.Region MenuPage.config 1913 1915 0 2498 := region_at (by decide) rows1913 rfl
theorem part1915 : shared.Region MenuPage.config 1915 1917 0 2498 := region_at (by decide) rows1915 rfl

theorem to1905 : shared.Region MenuPage.config 1901 1905 0 2498 := part1901.rows part1903
theorem to1907 : shared.Region MenuPage.config 1901 1907 0 2498 := to1905.rows part1905
theorem to1909 : shared.Region MenuPage.config 1901 1909 0 2498 := to1907.rows part1907
theorem to1911 : shared.Region MenuPage.config 1901 1911 0 2498 := to1909.rows part1909
theorem to1913 : shared.Region MenuPage.config 1901 1913 0 2498 := to1911.rows part1911
theorem to1915 : shared.Region MenuPage.config 1901 1915 0 2498 := to1913.rows part1913

/-- All rows of this module. -/
theorem region1901 : shared.Region MenuPage.config 1901 1917 0 2498 := to1915.rows part1915

end Domino.Motif.TreeChart
