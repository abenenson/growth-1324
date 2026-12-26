module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2461 to 2476 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2461 : rowsAt 2461 2 = true := by decide +kernel
theorem rows2463 : rowsAt 2463 2 = true := by decide +kernel
theorem rows2465 : rowsAt 2465 2 = true := by decide +kernel
theorem rows2467 : rowsAt 2467 2 = true := by decide +kernel
theorem rows2469 : rowsAt 2469 2 = true := by decide +kernel
theorem rows2471 : rowsAt 2471 2 = true := by decide +kernel
theorem rows2473 : rowsAt 2473 2 = true := by decide +kernel
theorem rows2475 : rowsAt 2475 2 = true := by decide +kernel

theorem part2461 : shared.Region MenuPage.config 2461 2463 0 2498 := region_at (by decide) rows2461 rfl
theorem part2463 : shared.Region MenuPage.config 2463 2465 0 2498 := region_at (by decide) rows2463 rfl
theorem part2465 : shared.Region MenuPage.config 2465 2467 0 2498 := region_at (by decide) rows2465 rfl
theorem part2467 : shared.Region MenuPage.config 2467 2469 0 2498 := region_at (by decide) rows2467 rfl
theorem part2469 : shared.Region MenuPage.config 2469 2471 0 2498 := region_at (by decide) rows2469 rfl
theorem part2471 : shared.Region MenuPage.config 2471 2473 0 2498 := region_at (by decide) rows2471 rfl
theorem part2473 : shared.Region MenuPage.config 2473 2475 0 2498 := region_at (by decide) rows2473 rfl
theorem part2475 : shared.Region MenuPage.config 2475 2477 0 2498 := region_at (by decide) rows2475 rfl

theorem to2465 : shared.Region MenuPage.config 2461 2465 0 2498 := part2461.rows part2463
theorem to2467 : shared.Region MenuPage.config 2461 2467 0 2498 := to2465.rows part2465
theorem to2469 : shared.Region MenuPage.config 2461 2469 0 2498 := to2467.rows part2467
theorem to2471 : shared.Region MenuPage.config 2461 2471 0 2498 := to2469.rows part2469
theorem to2473 : shared.Region MenuPage.config 2461 2473 0 2498 := to2471.rows part2471
theorem to2475 : shared.Region MenuPage.config 2461 2475 0 2498 := to2473.rows part2473

/-- All rows of this module. -/
theorem region2461 : shared.Region MenuPage.config 2461 2477 0 2498 := to2475.rows part2475

end Domino.Motif.TreeChart
