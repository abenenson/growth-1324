module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2429 to 2444 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2429 : rowsAt 2429 2 = true := by decide +kernel
theorem rows2431 : rowsAt 2431 2 = true := by decide +kernel
theorem rows2433 : rowsAt 2433 2 = true := by decide +kernel
theorem rows2435 : rowsAt 2435 2 = true := by decide +kernel
theorem rows2437 : rowsAt 2437 2 = true := by decide +kernel
theorem rows2439 : rowsAt 2439 2 = true := by decide +kernel
theorem rows2441 : rowsAt 2441 2 = true := by decide +kernel
theorem rows2443 : rowsAt 2443 2 = true := by decide +kernel

theorem part2429 : shared.Region MenuPage.config 2429 2431 0 2498 := region_at (by decide) rows2429 rfl
theorem part2431 : shared.Region MenuPage.config 2431 2433 0 2498 := region_at (by decide) rows2431 rfl
theorem part2433 : shared.Region MenuPage.config 2433 2435 0 2498 := region_at (by decide) rows2433 rfl
theorem part2435 : shared.Region MenuPage.config 2435 2437 0 2498 := region_at (by decide) rows2435 rfl
theorem part2437 : shared.Region MenuPage.config 2437 2439 0 2498 := region_at (by decide) rows2437 rfl
theorem part2439 : shared.Region MenuPage.config 2439 2441 0 2498 := region_at (by decide) rows2439 rfl
theorem part2441 : shared.Region MenuPage.config 2441 2443 0 2498 := region_at (by decide) rows2441 rfl
theorem part2443 : shared.Region MenuPage.config 2443 2445 0 2498 := region_at (by decide) rows2443 rfl

theorem to2433 : shared.Region MenuPage.config 2429 2433 0 2498 := part2429.rows part2431
theorem to2435 : shared.Region MenuPage.config 2429 2435 0 2498 := to2433.rows part2433
theorem to2437 : shared.Region MenuPage.config 2429 2437 0 2498 := to2435.rows part2435
theorem to2439 : shared.Region MenuPage.config 2429 2439 0 2498 := to2437.rows part2437
theorem to2441 : shared.Region MenuPage.config 2429 2441 0 2498 := to2439.rows part2439
theorem to2443 : shared.Region MenuPage.config 2429 2443 0 2498 := to2441.rows part2441

/-- All rows of this module. -/
theorem region2429 : shared.Region MenuPage.config 2429 2445 0 2498 := to2443.rows part2443

end Domino.Motif.TreeChart
