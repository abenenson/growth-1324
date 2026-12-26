module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1917 to 1932 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1917 : rowsAt 1917 2 = true := by decide +kernel
theorem rows1919 : rowsAt 1919 2 = true := by decide +kernel
theorem rows1921 : rowsAt 1921 2 = true := by decide +kernel
theorem rows1923 : rowsAt 1923 2 = true := by decide +kernel
theorem rows1925 : rowsAt 1925 2 = true := by decide +kernel
theorem rows1927 : rowsAt 1927 2 = true := by decide +kernel
theorem rows1929 : rowsAt 1929 2 = true := by decide +kernel
theorem rows1931 : rowsAt 1931 2 = true := by decide +kernel

theorem part1917 : shared.Region MenuPage.config 1917 1919 0 2498 := region_at (by decide) rows1917 rfl
theorem part1919 : shared.Region MenuPage.config 1919 1921 0 2498 := region_at (by decide) rows1919 rfl
theorem part1921 : shared.Region MenuPage.config 1921 1923 0 2498 := region_at (by decide) rows1921 rfl
theorem part1923 : shared.Region MenuPage.config 1923 1925 0 2498 := region_at (by decide) rows1923 rfl
theorem part1925 : shared.Region MenuPage.config 1925 1927 0 2498 := region_at (by decide) rows1925 rfl
theorem part1927 : shared.Region MenuPage.config 1927 1929 0 2498 := region_at (by decide) rows1927 rfl
theorem part1929 : shared.Region MenuPage.config 1929 1931 0 2498 := region_at (by decide) rows1929 rfl
theorem part1931 : shared.Region MenuPage.config 1931 1933 0 2498 := region_at (by decide) rows1931 rfl

theorem to1921 : shared.Region MenuPage.config 1917 1921 0 2498 := part1917.rows part1919
theorem to1923 : shared.Region MenuPage.config 1917 1923 0 2498 := to1921.rows part1921
theorem to1925 : shared.Region MenuPage.config 1917 1925 0 2498 := to1923.rows part1923
theorem to1927 : shared.Region MenuPage.config 1917 1927 0 2498 := to1925.rows part1925
theorem to1929 : shared.Region MenuPage.config 1917 1929 0 2498 := to1927.rows part1927
theorem to1931 : shared.Region MenuPage.config 1917 1931 0 2498 := to1929.rows part1929

/-- All rows of this module. -/
theorem region1917 : shared.Region MenuPage.config 1917 1933 0 2498 := to1931.rows part1931

end Domino.Motif.TreeChart
