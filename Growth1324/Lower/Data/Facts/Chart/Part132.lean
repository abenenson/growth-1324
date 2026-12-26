module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2413 to 2428 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2413 : rowsAt 2413 2 = true := by decide +kernel
theorem rows2415 : rowsAt 2415 2 = true := by decide +kernel
theorem rows2417 : rowsAt 2417 2 = true := by decide +kernel
theorem rows2419 : rowsAt 2419 2 = true := by decide +kernel
theorem rows2421 : rowsAt 2421 2 = true := by decide +kernel
theorem rows2423 : rowsAt 2423 2 = true := by decide +kernel
theorem rows2425 : rowsAt 2425 2 = true := by decide +kernel
theorem rows2427 : rowsAt 2427 2 = true := by decide +kernel

theorem part2413 : shared.Region MenuPage.config 2413 2415 0 2498 := region_at (by decide) rows2413 rfl
theorem part2415 : shared.Region MenuPage.config 2415 2417 0 2498 := region_at (by decide) rows2415 rfl
theorem part2417 : shared.Region MenuPage.config 2417 2419 0 2498 := region_at (by decide) rows2417 rfl
theorem part2419 : shared.Region MenuPage.config 2419 2421 0 2498 := region_at (by decide) rows2419 rfl
theorem part2421 : shared.Region MenuPage.config 2421 2423 0 2498 := region_at (by decide) rows2421 rfl
theorem part2423 : shared.Region MenuPage.config 2423 2425 0 2498 := region_at (by decide) rows2423 rfl
theorem part2425 : shared.Region MenuPage.config 2425 2427 0 2498 := region_at (by decide) rows2425 rfl
theorem part2427 : shared.Region MenuPage.config 2427 2429 0 2498 := region_at (by decide) rows2427 rfl

theorem to2417 : shared.Region MenuPage.config 2413 2417 0 2498 := part2413.rows part2415
theorem to2419 : shared.Region MenuPage.config 2413 2419 0 2498 := to2417.rows part2417
theorem to2421 : shared.Region MenuPage.config 2413 2421 0 2498 := to2419.rows part2419
theorem to2423 : shared.Region MenuPage.config 2413 2423 0 2498 := to2421.rows part2421
theorem to2425 : shared.Region MenuPage.config 2413 2425 0 2498 := to2423.rows part2423
theorem to2427 : shared.Region MenuPage.config 2413 2427 0 2498 := to2425.rows part2425

/-- All rows of this module. -/
theorem region2413 : shared.Region MenuPage.config 2413 2429 0 2498 := to2427.rows part2427

end Domino.Motif.TreeChart
