module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2013 to 2028 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2013 : rowsAt 2013 2 = true := by decide +kernel
theorem rows2015 : rowsAt 2015 2 = true := by decide +kernel
theorem rows2017 : rowsAt 2017 2 = true := by decide +kernel
theorem rows2019 : rowsAt 2019 2 = true := by decide +kernel
theorem rows2021 : rowsAt 2021 2 = true := by decide +kernel
theorem rows2023 : rowsAt 2023 2 = true := by decide +kernel
theorem rows2025 : rowsAt 2025 2 = true := by decide +kernel
theorem rows2027 : rowsAt 2027 2 = true := by decide +kernel

theorem part2013 : shared.Region MenuPage.config 2013 2015 0 2498 := region_at (by decide) rows2013 rfl
theorem part2015 : shared.Region MenuPage.config 2015 2017 0 2498 := region_at (by decide) rows2015 rfl
theorem part2017 : shared.Region MenuPage.config 2017 2019 0 2498 := region_at (by decide) rows2017 rfl
theorem part2019 : shared.Region MenuPage.config 2019 2021 0 2498 := region_at (by decide) rows2019 rfl
theorem part2021 : shared.Region MenuPage.config 2021 2023 0 2498 := region_at (by decide) rows2021 rfl
theorem part2023 : shared.Region MenuPage.config 2023 2025 0 2498 := region_at (by decide) rows2023 rfl
theorem part2025 : shared.Region MenuPage.config 2025 2027 0 2498 := region_at (by decide) rows2025 rfl
theorem part2027 : shared.Region MenuPage.config 2027 2029 0 2498 := region_at (by decide) rows2027 rfl

theorem to2017 : shared.Region MenuPage.config 2013 2017 0 2498 := part2013.rows part2015
theorem to2019 : shared.Region MenuPage.config 2013 2019 0 2498 := to2017.rows part2017
theorem to2021 : shared.Region MenuPage.config 2013 2021 0 2498 := to2019.rows part2019
theorem to2023 : shared.Region MenuPage.config 2013 2023 0 2498 := to2021.rows part2021
theorem to2025 : shared.Region MenuPage.config 2013 2025 0 2498 := to2023.rows part2023
theorem to2027 : shared.Region MenuPage.config 2013 2027 0 2498 := to2025.rows part2025

/-- All rows of this module. -/
theorem region2013 : shared.Region MenuPage.config 2013 2029 0 2498 := to2027.rows part2027

end Domino.Motif.TreeChart
