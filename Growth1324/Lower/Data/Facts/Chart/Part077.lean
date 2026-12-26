module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1533 to 1548 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1533 : rowsAt 1533 2 = true := by decide +kernel
theorem rows1535 : rowsAt 1535 2 = true := by decide +kernel
theorem rows1537 : rowsAt 1537 2 = true := by decide +kernel
theorem rows1539 : rowsAt 1539 2 = true := by decide +kernel
theorem rows1541 : rowsAt 1541 2 = true := by decide +kernel
theorem rows1543 : rowsAt 1543 2 = true := by decide +kernel
theorem rows1545 : rowsAt 1545 2 = true := by decide +kernel
theorem rows1547 : rowsAt 1547 2 = true := by decide +kernel

theorem part1533 : shared.Region MenuPage.config 1533 1535 0 2498 := region_at (by decide) rows1533 rfl
theorem part1535 : shared.Region MenuPage.config 1535 1537 0 2498 := region_at (by decide) rows1535 rfl
theorem part1537 : shared.Region MenuPage.config 1537 1539 0 2498 := region_at (by decide) rows1537 rfl
theorem part1539 : shared.Region MenuPage.config 1539 1541 0 2498 := region_at (by decide) rows1539 rfl
theorem part1541 : shared.Region MenuPage.config 1541 1543 0 2498 := region_at (by decide) rows1541 rfl
theorem part1543 : shared.Region MenuPage.config 1543 1545 0 2498 := region_at (by decide) rows1543 rfl
theorem part1545 : shared.Region MenuPage.config 1545 1547 0 2498 := region_at (by decide) rows1545 rfl
theorem part1547 : shared.Region MenuPage.config 1547 1549 0 2498 := region_at (by decide) rows1547 rfl

theorem to1537 : shared.Region MenuPage.config 1533 1537 0 2498 := part1533.rows part1535
theorem to1539 : shared.Region MenuPage.config 1533 1539 0 2498 := to1537.rows part1537
theorem to1541 : shared.Region MenuPage.config 1533 1541 0 2498 := to1539.rows part1539
theorem to1543 : shared.Region MenuPage.config 1533 1543 0 2498 := to1541.rows part1541
theorem to1545 : shared.Region MenuPage.config 1533 1545 0 2498 := to1543.rows part1543
theorem to1547 : shared.Region MenuPage.config 1533 1547 0 2498 := to1545.rows part1545

/-- All rows of this module. -/
theorem region1533 : shared.Region MenuPage.config 1533 1549 0 2498 := to1547.rows part1547

end Domino.Motif.TreeChart
