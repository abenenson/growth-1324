module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2093 to 2108 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2093 : rowsAt 2093 2 = true := by decide +kernel
theorem rows2095 : rowsAt 2095 2 = true := by decide +kernel
theorem rows2097 : rowsAt 2097 2 = true := by decide +kernel
theorem rows2099 : rowsAt 2099 2 = true := by decide +kernel
theorem rows2101 : rowsAt 2101 2 = true := by decide +kernel
theorem rows2103 : rowsAt 2103 2 = true := by decide +kernel
theorem rows2105 : rowsAt 2105 2 = true := by decide +kernel
theorem rows2107 : rowsAt 2107 2 = true := by decide +kernel

theorem part2093 : shared.Region MenuPage.config 2093 2095 0 2498 := region_at (by decide) rows2093 rfl
theorem part2095 : shared.Region MenuPage.config 2095 2097 0 2498 := region_at (by decide) rows2095 rfl
theorem part2097 : shared.Region MenuPage.config 2097 2099 0 2498 := region_at (by decide) rows2097 rfl
theorem part2099 : shared.Region MenuPage.config 2099 2101 0 2498 := region_at (by decide) rows2099 rfl
theorem part2101 : shared.Region MenuPage.config 2101 2103 0 2498 := region_at (by decide) rows2101 rfl
theorem part2103 : shared.Region MenuPage.config 2103 2105 0 2498 := region_at (by decide) rows2103 rfl
theorem part2105 : shared.Region MenuPage.config 2105 2107 0 2498 := region_at (by decide) rows2105 rfl
theorem part2107 : shared.Region MenuPage.config 2107 2109 0 2498 := region_at (by decide) rows2107 rfl

theorem to2097 : shared.Region MenuPage.config 2093 2097 0 2498 := part2093.rows part2095
theorem to2099 : shared.Region MenuPage.config 2093 2099 0 2498 := to2097.rows part2097
theorem to2101 : shared.Region MenuPage.config 2093 2101 0 2498 := to2099.rows part2099
theorem to2103 : shared.Region MenuPage.config 2093 2103 0 2498 := to2101.rows part2101
theorem to2105 : shared.Region MenuPage.config 2093 2105 0 2498 := to2103.rows part2103
theorem to2107 : shared.Region MenuPage.config 2093 2107 0 2498 := to2105.rows part2105

/-- All rows of this module. -/
theorem region2093 : shared.Region MenuPage.config 2093 2109 0 2498 := to2107.rows part2107

end Domino.Motif.TreeChart
