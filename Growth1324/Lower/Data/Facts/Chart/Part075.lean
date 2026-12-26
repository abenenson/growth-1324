module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1501 to 1516 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1501 : rowsAt 1501 2 = true := by decide +kernel
theorem rows1503 : rowsAt 1503 2 = true := by decide +kernel
theorem rows1505 : rowsAt 1505 2 = true := by decide +kernel
theorem rows1507 : rowsAt 1507 2 = true := by decide +kernel
theorem rows1509 : rowsAt 1509 2 = true := by decide +kernel
theorem rows1511 : rowsAt 1511 2 = true := by decide +kernel
theorem rows1513 : rowsAt 1513 2 = true := by decide +kernel
theorem rows1515 : rowsAt 1515 2 = true := by decide +kernel

theorem part1501 : shared.Region MenuPage.config 1501 1503 0 2498 := region_at (by decide) rows1501 rfl
theorem part1503 : shared.Region MenuPage.config 1503 1505 0 2498 := region_at (by decide) rows1503 rfl
theorem part1505 : shared.Region MenuPage.config 1505 1507 0 2498 := region_at (by decide) rows1505 rfl
theorem part1507 : shared.Region MenuPage.config 1507 1509 0 2498 := region_at (by decide) rows1507 rfl
theorem part1509 : shared.Region MenuPage.config 1509 1511 0 2498 := region_at (by decide) rows1509 rfl
theorem part1511 : shared.Region MenuPage.config 1511 1513 0 2498 := region_at (by decide) rows1511 rfl
theorem part1513 : shared.Region MenuPage.config 1513 1515 0 2498 := region_at (by decide) rows1513 rfl
theorem part1515 : shared.Region MenuPage.config 1515 1517 0 2498 := region_at (by decide) rows1515 rfl

theorem to1505 : shared.Region MenuPage.config 1501 1505 0 2498 := part1501.rows part1503
theorem to1507 : shared.Region MenuPage.config 1501 1507 0 2498 := to1505.rows part1505
theorem to1509 : shared.Region MenuPage.config 1501 1509 0 2498 := to1507.rows part1507
theorem to1511 : shared.Region MenuPage.config 1501 1511 0 2498 := to1509.rows part1509
theorem to1513 : shared.Region MenuPage.config 1501 1513 0 2498 := to1511.rows part1511
theorem to1515 : shared.Region MenuPage.config 1501 1515 0 2498 := to1513.rows part1513

/-- All rows of this module. -/
theorem region1501 : shared.Region MenuPage.config 1501 1517 0 2498 := to1515.rows part1515

end Domino.Motif.TreeChart
