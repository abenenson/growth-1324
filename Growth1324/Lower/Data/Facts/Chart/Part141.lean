module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2557 to 2572 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2557 : rowsAt 2557 2 = true := by decide +kernel
theorem rows2559 : rowsAt 2559 2 = true := by decide +kernel
theorem rows2561 : rowsAt 2561 2 = true := by decide +kernel
theorem rows2563 : rowsAt 2563 2 = true := by decide +kernel
theorem rows2565 : rowsAt 2565 2 = true := by decide +kernel
theorem rows2567 : rowsAt 2567 2 = true := by decide +kernel
theorem rows2569 : rowsAt 2569 2 = true := by decide +kernel
theorem rows2571 : rowsAt 2571 2 = true := by decide +kernel

theorem part2557 : shared.Region MenuPage.config 2557 2559 0 2498 := region_at (by decide) rows2557 rfl
theorem part2559 : shared.Region MenuPage.config 2559 2561 0 2498 := region_at (by decide) rows2559 rfl
theorem part2561 : shared.Region MenuPage.config 2561 2563 0 2498 := region_at (by decide) rows2561 rfl
theorem part2563 : shared.Region MenuPage.config 2563 2565 0 2498 := region_at (by decide) rows2563 rfl
theorem part2565 : shared.Region MenuPage.config 2565 2567 0 2498 := region_at (by decide) rows2565 rfl
theorem part2567 : shared.Region MenuPage.config 2567 2569 0 2498 := region_at (by decide) rows2567 rfl
theorem part2569 : shared.Region MenuPage.config 2569 2571 0 2498 := region_at (by decide) rows2569 rfl
theorem part2571 : shared.Region MenuPage.config 2571 2573 0 2498 := region_at (by decide) rows2571 rfl

theorem to2561 : shared.Region MenuPage.config 2557 2561 0 2498 := part2557.rows part2559
theorem to2563 : shared.Region MenuPage.config 2557 2563 0 2498 := to2561.rows part2561
theorem to2565 : shared.Region MenuPage.config 2557 2565 0 2498 := to2563.rows part2563
theorem to2567 : shared.Region MenuPage.config 2557 2567 0 2498 := to2565.rows part2565
theorem to2569 : shared.Region MenuPage.config 2557 2569 0 2498 := to2567.rows part2567
theorem to2571 : shared.Region MenuPage.config 2557 2571 0 2498 := to2569.rows part2569

/-- All rows of this module. -/
theorem region2557 : shared.Region MenuPage.config 2557 2573 0 2498 := to2571.rows part2571

end Domino.Motif.TreeChart
