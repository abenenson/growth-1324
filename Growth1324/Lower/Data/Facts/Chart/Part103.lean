module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1949 to 1964 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1949 : rowsAt 1949 2 = true := by decide +kernel
theorem rows1951 : rowsAt 1951 2 = true := by decide +kernel
theorem rows1953 : rowsAt 1953 2 = true := by decide +kernel
theorem rows1955 : rowsAt 1955 2 = true := by decide +kernel
theorem rows1957 : rowsAt 1957 2 = true := by decide +kernel
theorem rows1959 : rowsAt 1959 2 = true := by decide +kernel
theorem rows1961 : rowsAt 1961 2 = true := by decide +kernel
theorem rows1963 : rowsAt 1963 2 = true := by decide +kernel

theorem part1949 : shared.Region MenuPage.config 1949 1951 0 2498 := region_at (by decide) rows1949 rfl
theorem part1951 : shared.Region MenuPage.config 1951 1953 0 2498 := region_at (by decide) rows1951 rfl
theorem part1953 : shared.Region MenuPage.config 1953 1955 0 2498 := region_at (by decide) rows1953 rfl
theorem part1955 : shared.Region MenuPage.config 1955 1957 0 2498 := region_at (by decide) rows1955 rfl
theorem part1957 : shared.Region MenuPage.config 1957 1959 0 2498 := region_at (by decide) rows1957 rfl
theorem part1959 : shared.Region MenuPage.config 1959 1961 0 2498 := region_at (by decide) rows1959 rfl
theorem part1961 : shared.Region MenuPage.config 1961 1963 0 2498 := region_at (by decide) rows1961 rfl
theorem part1963 : shared.Region MenuPage.config 1963 1965 0 2498 := region_at (by decide) rows1963 rfl

theorem to1953 : shared.Region MenuPage.config 1949 1953 0 2498 := part1949.rows part1951
theorem to1955 : shared.Region MenuPage.config 1949 1955 0 2498 := to1953.rows part1953
theorem to1957 : shared.Region MenuPage.config 1949 1957 0 2498 := to1955.rows part1955
theorem to1959 : shared.Region MenuPage.config 1949 1959 0 2498 := to1957.rows part1957
theorem to1961 : shared.Region MenuPage.config 1949 1961 0 2498 := to1959.rows part1959
theorem to1963 : shared.Region MenuPage.config 1949 1963 0 2498 := to1961.rows part1961

/-- All rows of this module. -/
theorem region1949 : shared.Region MenuPage.config 1949 1965 0 2498 := to1963.rows part1963

end Domino.Motif.TreeChart
