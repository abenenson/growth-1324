module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1741 to 1756 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1741 : rowsAt 1741 2 = true := by decide +kernel
theorem rows1743 : rowsAt 1743 2 = true := by decide +kernel
theorem rows1745 : rowsAt 1745 2 = true := by decide +kernel
theorem rows1747 : rowsAt 1747 2 = true := by decide +kernel
theorem rows1749 : rowsAt 1749 2 = true := by decide +kernel
theorem rows1751 : rowsAt 1751 2 = true := by decide +kernel
theorem rows1753 : rowsAt 1753 2 = true := by decide +kernel
theorem rows1755 : rowsAt 1755 2 = true := by decide +kernel

theorem part1741 : shared.Region MenuPage.config 1741 1743 0 2498 := region_at (by decide) rows1741 rfl
theorem part1743 : shared.Region MenuPage.config 1743 1745 0 2498 := region_at (by decide) rows1743 rfl
theorem part1745 : shared.Region MenuPage.config 1745 1747 0 2498 := region_at (by decide) rows1745 rfl
theorem part1747 : shared.Region MenuPage.config 1747 1749 0 2498 := region_at (by decide) rows1747 rfl
theorem part1749 : shared.Region MenuPage.config 1749 1751 0 2498 := region_at (by decide) rows1749 rfl
theorem part1751 : shared.Region MenuPage.config 1751 1753 0 2498 := region_at (by decide) rows1751 rfl
theorem part1753 : shared.Region MenuPage.config 1753 1755 0 2498 := region_at (by decide) rows1753 rfl
theorem part1755 : shared.Region MenuPage.config 1755 1757 0 2498 := region_at (by decide) rows1755 rfl

theorem to1745 : shared.Region MenuPage.config 1741 1745 0 2498 := part1741.rows part1743
theorem to1747 : shared.Region MenuPage.config 1741 1747 0 2498 := to1745.rows part1745
theorem to1749 : shared.Region MenuPage.config 1741 1749 0 2498 := to1747.rows part1747
theorem to1751 : shared.Region MenuPage.config 1741 1751 0 2498 := to1749.rows part1749
theorem to1753 : shared.Region MenuPage.config 1741 1753 0 2498 := to1751.rows part1751
theorem to1755 : shared.Region MenuPage.config 1741 1755 0 2498 := to1753.rows part1753

/-- All rows of this module. -/
theorem region1741 : shared.Region MenuPage.config 1741 1757 0 2498 := to1755.rows part1755

end Domino.Motif.TreeChart
