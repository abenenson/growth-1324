module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 505 to 528 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows505 : rowsAt 505 3 = true := by decide +kernel
theorem rows508 : rowsAt 508 3 = true := by decide +kernel
theorem rows511 : rowsAt 511 3 = true := by decide +kernel
theorem rows514 : rowsAt 514 3 = true := by decide +kernel
theorem rows517 : rowsAt 517 3 = true := by decide +kernel
theorem rows520 : rowsAt 520 3 = true := by decide +kernel
theorem rows523 : rowsAt 523 3 = true := by decide +kernel
theorem rows526 : rowsAt 526 3 = true := by decide +kernel

theorem part505 : shared.Region MenuPage.config 505 508 0 2498 := region_at (by decide) rows505 rfl
theorem part508 : shared.Region MenuPage.config 508 511 0 2498 := region_at (by decide) rows508 rfl
theorem part511 : shared.Region MenuPage.config 511 514 0 2498 := region_at (by decide) rows511 rfl
theorem part514 : shared.Region MenuPage.config 514 517 0 2498 := region_at (by decide) rows514 rfl
theorem part517 : shared.Region MenuPage.config 517 520 0 2498 := region_at (by decide) rows517 rfl
theorem part520 : shared.Region MenuPage.config 520 523 0 2498 := region_at (by decide) rows520 rfl
theorem part523 : shared.Region MenuPage.config 523 526 0 2498 := region_at (by decide) rows523 rfl
theorem part526 : shared.Region MenuPage.config 526 529 0 2498 := region_at (by decide) rows526 rfl

theorem to511 : shared.Region MenuPage.config 505 511 0 2498 := part505.rows part508
theorem to514 : shared.Region MenuPage.config 505 514 0 2498 := to511.rows part511
theorem to517 : shared.Region MenuPage.config 505 517 0 2498 := to514.rows part514
theorem to520 : shared.Region MenuPage.config 505 520 0 2498 := to517.rows part517
theorem to523 : shared.Region MenuPage.config 505 523 0 2498 := to520.rows part520
theorem to526 : shared.Region MenuPage.config 505 526 0 2498 := to523.rows part523

/-- All rows of this module. -/
theorem region505 : shared.Region MenuPage.config 505 529 0 2498 := to526.rows part526

end Domino.Motif.TreeChart
