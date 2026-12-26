module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 529 to 552 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows529 : rowsAt 529 3 = true := by decide +kernel
theorem rows532 : rowsAt 532 3 = true := by decide +kernel
theorem rows535 : rowsAt 535 3 = true := by decide +kernel
theorem rows538 : rowsAt 538 3 = true := by decide +kernel
theorem rows541 : rowsAt 541 3 = true := by decide +kernel
theorem rows544 : rowsAt 544 3 = true := by decide +kernel
theorem rows547 : rowsAt 547 3 = true := by decide +kernel
theorem rows550 : rowsAt 550 3 = true := by decide +kernel

theorem part529 : shared.Region MenuPage.config 529 532 0 2498 := region_at (by decide) rows529 rfl
theorem part532 : shared.Region MenuPage.config 532 535 0 2498 := region_at (by decide) rows532 rfl
theorem part535 : shared.Region MenuPage.config 535 538 0 2498 := region_at (by decide) rows535 rfl
theorem part538 : shared.Region MenuPage.config 538 541 0 2498 := region_at (by decide) rows538 rfl
theorem part541 : shared.Region MenuPage.config 541 544 0 2498 := region_at (by decide) rows541 rfl
theorem part544 : shared.Region MenuPage.config 544 547 0 2498 := region_at (by decide) rows544 rfl
theorem part547 : shared.Region MenuPage.config 547 550 0 2498 := region_at (by decide) rows547 rfl
theorem part550 : shared.Region MenuPage.config 550 553 0 2498 := region_at (by decide) rows550 rfl

theorem to535 : shared.Region MenuPage.config 529 535 0 2498 := part529.rows part532
theorem to538 : shared.Region MenuPage.config 529 538 0 2498 := to535.rows part535
theorem to541 : shared.Region MenuPage.config 529 541 0 2498 := to538.rows part538
theorem to544 : shared.Region MenuPage.config 529 544 0 2498 := to541.rows part541
theorem to547 : shared.Region MenuPage.config 529 547 0 2498 := to544.rows part544
theorem to550 : shared.Region MenuPage.config 529 550 0 2498 := to547.rows part547

/-- All rows of this module. -/
theorem region529 : shared.Region MenuPage.config 529 553 0 2498 := to550.rows part550

end Domino.Motif.TreeChart
