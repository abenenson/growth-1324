module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 433 to 456 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows433 : rowsAt 433 3 = true := by decide +kernel
theorem rows436 : rowsAt 436 3 = true := by decide +kernel
theorem rows439 : rowsAt 439 3 = true := by decide +kernel
theorem rows442 : rowsAt 442 3 = true := by decide +kernel
theorem rows445 : rowsAt 445 3 = true := by decide +kernel
theorem rows448 : rowsAt 448 3 = true := by decide +kernel
theorem rows451 : rowsAt 451 3 = true := by decide +kernel
theorem rows454 : rowsAt 454 3 = true := by decide +kernel

theorem part433 : shared.Region MenuPage.config 433 436 0 2498 := region_at (by decide) rows433 rfl
theorem part436 : shared.Region MenuPage.config 436 439 0 2498 := region_at (by decide) rows436 rfl
theorem part439 : shared.Region MenuPage.config 439 442 0 2498 := region_at (by decide) rows439 rfl
theorem part442 : shared.Region MenuPage.config 442 445 0 2498 := region_at (by decide) rows442 rfl
theorem part445 : shared.Region MenuPage.config 445 448 0 2498 := region_at (by decide) rows445 rfl
theorem part448 : shared.Region MenuPage.config 448 451 0 2498 := region_at (by decide) rows448 rfl
theorem part451 : shared.Region MenuPage.config 451 454 0 2498 := region_at (by decide) rows451 rfl
theorem part454 : shared.Region MenuPage.config 454 457 0 2498 := region_at (by decide) rows454 rfl

theorem to439 : shared.Region MenuPage.config 433 439 0 2498 := part433.rows part436
theorem to442 : shared.Region MenuPage.config 433 442 0 2498 := to439.rows part439
theorem to445 : shared.Region MenuPage.config 433 445 0 2498 := to442.rows part442
theorem to448 : shared.Region MenuPage.config 433 448 0 2498 := to445.rows part445
theorem to451 : shared.Region MenuPage.config 433 451 0 2498 := to448.rows part448
theorem to454 : shared.Region MenuPage.config 433 454 0 2498 := to451.rows part451

/-- All rows of this module. -/
theorem region433 : shared.Region MenuPage.config 433 457 0 2498 := to454.rows part454

end Domino.Motif.TreeChart
