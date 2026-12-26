module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2077 to 2092 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2077 : rowsAt 2077 2 = true := by decide +kernel
theorem rows2079 : rowsAt 2079 2 = true := by decide +kernel
theorem rows2081 : rowsAt 2081 2 = true := by decide +kernel
theorem rows2083 : rowsAt 2083 2 = true := by decide +kernel
theorem rows2085 : rowsAt 2085 2 = true := by decide +kernel
theorem rows2087 : rowsAt 2087 2 = true := by decide +kernel
theorem rows2089 : rowsAt 2089 2 = true := by decide +kernel
theorem rows2091 : rowsAt 2091 2 = true := by decide +kernel

theorem part2077 : shared.Region MenuPage.config 2077 2079 0 2498 := region_at (by decide) rows2077 rfl
theorem part2079 : shared.Region MenuPage.config 2079 2081 0 2498 := region_at (by decide) rows2079 rfl
theorem part2081 : shared.Region MenuPage.config 2081 2083 0 2498 := region_at (by decide) rows2081 rfl
theorem part2083 : shared.Region MenuPage.config 2083 2085 0 2498 := region_at (by decide) rows2083 rfl
theorem part2085 : shared.Region MenuPage.config 2085 2087 0 2498 := region_at (by decide) rows2085 rfl
theorem part2087 : shared.Region MenuPage.config 2087 2089 0 2498 := region_at (by decide) rows2087 rfl
theorem part2089 : shared.Region MenuPage.config 2089 2091 0 2498 := region_at (by decide) rows2089 rfl
theorem part2091 : shared.Region MenuPage.config 2091 2093 0 2498 := region_at (by decide) rows2091 rfl

theorem to2081 : shared.Region MenuPage.config 2077 2081 0 2498 := part2077.rows part2079
theorem to2083 : shared.Region MenuPage.config 2077 2083 0 2498 := to2081.rows part2081
theorem to2085 : shared.Region MenuPage.config 2077 2085 0 2498 := to2083.rows part2083
theorem to2087 : shared.Region MenuPage.config 2077 2087 0 2498 := to2085.rows part2085
theorem to2089 : shared.Region MenuPage.config 2077 2089 0 2498 := to2087.rows part2087
theorem to2091 : shared.Region MenuPage.config 2077 2091 0 2498 := to2089.rows part2089

/-- All rows of this module. -/
theorem region2077 : shared.Region MenuPage.config 2077 2093 0 2498 := to2091.rows part2091

end Domino.Motif.TreeChart
