module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2509 to 2524 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2509 : rowsAt 2509 2 = true := by decide +kernel
theorem rows2511 : rowsAt 2511 2 = true := by decide +kernel
theorem rows2513 : rowsAt 2513 2 = true := by decide +kernel
theorem rows2515 : rowsAt 2515 2 = true := by decide +kernel
theorem rows2517 : rowsAt 2517 2 = true := by decide +kernel
theorem rows2519 : rowsAt 2519 2 = true := by decide +kernel
theorem rows2521 : rowsAt 2521 2 = true := by decide +kernel
theorem rows2523 : rowsAt 2523 2 = true := by decide +kernel

theorem part2509 : shared.Region MenuPage.config 2509 2511 0 2498 := region_at (by decide) rows2509 rfl
theorem part2511 : shared.Region MenuPage.config 2511 2513 0 2498 := region_at (by decide) rows2511 rfl
theorem part2513 : shared.Region MenuPage.config 2513 2515 0 2498 := region_at (by decide) rows2513 rfl
theorem part2515 : shared.Region MenuPage.config 2515 2517 0 2498 := region_at (by decide) rows2515 rfl
theorem part2517 : shared.Region MenuPage.config 2517 2519 0 2498 := region_at (by decide) rows2517 rfl
theorem part2519 : shared.Region MenuPage.config 2519 2521 0 2498 := region_at (by decide) rows2519 rfl
theorem part2521 : shared.Region MenuPage.config 2521 2523 0 2498 := region_at (by decide) rows2521 rfl
theorem part2523 : shared.Region MenuPage.config 2523 2525 0 2498 := region_at (by decide) rows2523 rfl

theorem to2513 : shared.Region MenuPage.config 2509 2513 0 2498 := part2509.rows part2511
theorem to2515 : shared.Region MenuPage.config 2509 2515 0 2498 := to2513.rows part2513
theorem to2517 : shared.Region MenuPage.config 2509 2517 0 2498 := to2515.rows part2515
theorem to2519 : shared.Region MenuPage.config 2509 2519 0 2498 := to2517.rows part2517
theorem to2521 : shared.Region MenuPage.config 2509 2521 0 2498 := to2519.rows part2519
theorem to2523 : shared.Region MenuPage.config 2509 2523 0 2498 := to2521.rows part2521

/-- All rows of this module. -/
theorem region2509 : shared.Region MenuPage.config 2509 2525 0 2498 := to2523.rows part2523

end Domino.Motif.TreeChart
