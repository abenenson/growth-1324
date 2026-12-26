module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1965 to 1980 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1965 : rowsAt 1965 2 = true := by decide +kernel
theorem rows1967 : rowsAt 1967 2 = true := by decide +kernel
theorem rows1969 : rowsAt 1969 2 = true := by decide +kernel
theorem rows1971 : rowsAt 1971 2 = true := by decide +kernel
theorem rows1973 : rowsAt 1973 2 = true := by decide +kernel
theorem rows1975 : rowsAt 1975 2 = true := by decide +kernel
theorem rows1977 : rowsAt 1977 2 = true := by decide +kernel
theorem rows1979 : rowsAt 1979 2 = true := by decide +kernel

theorem part1965 : shared.Region MenuPage.config 1965 1967 0 2498 := region_at (by decide) rows1965 rfl
theorem part1967 : shared.Region MenuPage.config 1967 1969 0 2498 := region_at (by decide) rows1967 rfl
theorem part1969 : shared.Region MenuPage.config 1969 1971 0 2498 := region_at (by decide) rows1969 rfl
theorem part1971 : shared.Region MenuPage.config 1971 1973 0 2498 := region_at (by decide) rows1971 rfl
theorem part1973 : shared.Region MenuPage.config 1973 1975 0 2498 := region_at (by decide) rows1973 rfl
theorem part1975 : shared.Region MenuPage.config 1975 1977 0 2498 := region_at (by decide) rows1975 rfl
theorem part1977 : shared.Region MenuPage.config 1977 1979 0 2498 := region_at (by decide) rows1977 rfl
theorem part1979 : shared.Region MenuPage.config 1979 1981 0 2498 := region_at (by decide) rows1979 rfl

theorem to1969 : shared.Region MenuPage.config 1965 1969 0 2498 := part1965.rows part1967
theorem to1971 : shared.Region MenuPage.config 1965 1971 0 2498 := to1969.rows part1969
theorem to1973 : shared.Region MenuPage.config 1965 1973 0 2498 := to1971.rows part1971
theorem to1975 : shared.Region MenuPage.config 1965 1975 0 2498 := to1973.rows part1973
theorem to1977 : shared.Region MenuPage.config 1965 1977 0 2498 := to1975.rows part1975
theorem to1979 : shared.Region MenuPage.config 1965 1979 0 2498 := to1977.rows part1977

/-- All rows of this module. -/
theorem region1965 : shared.Region MenuPage.config 1965 1981 0 2498 := to1979.rows part1979

end Domino.Motif.TreeChart
