module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1757 to 1772 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1757 : rowsAt 1757 2 = true := by decide +kernel
theorem rows1759 : rowsAt 1759 2 = true := by decide +kernel
theorem rows1761 : rowsAt 1761 2 = true := by decide +kernel
theorem rows1763 : rowsAt 1763 2 = true := by decide +kernel
theorem rows1765 : rowsAt 1765 2 = true := by decide +kernel
theorem rows1767 : rowsAt 1767 2 = true := by decide +kernel
theorem rows1769 : rowsAt 1769 2 = true := by decide +kernel
theorem rows1771 : rowsAt 1771 2 = true := by decide +kernel

theorem part1757 : shared.Region MenuPage.config 1757 1759 0 2498 := region_at (by decide) rows1757 rfl
theorem part1759 : shared.Region MenuPage.config 1759 1761 0 2498 := region_at (by decide) rows1759 rfl
theorem part1761 : shared.Region MenuPage.config 1761 1763 0 2498 := region_at (by decide) rows1761 rfl
theorem part1763 : shared.Region MenuPage.config 1763 1765 0 2498 := region_at (by decide) rows1763 rfl
theorem part1765 : shared.Region MenuPage.config 1765 1767 0 2498 := region_at (by decide) rows1765 rfl
theorem part1767 : shared.Region MenuPage.config 1767 1769 0 2498 := region_at (by decide) rows1767 rfl
theorem part1769 : shared.Region MenuPage.config 1769 1771 0 2498 := region_at (by decide) rows1769 rfl
theorem part1771 : shared.Region MenuPage.config 1771 1773 0 2498 := region_at (by decide) rows1771 rfl

theorem to1761 : shared.Region MenuPage.config 1757 1761 0 2498 := part1757.rows part1759
theorem to1763 : shared.Region MenuPage.config 1757 1763 0 2498 := to1761.rows part1761
theorem to1765 : shared.Region MenuPage.config 1757 1765 0 2498 := to1763.rows part1763
theorem to1767 : shared.Region MenuPage.config 1757 1767 0 2498 := to1765.rows part1765
theorem to1769 : shared.Region MenuPage.config 1757 1769 0 2498 := to1767.rows part1767
theorem to1771 : shared.Region MenuPage.config 1757 1771 0 2498 := to1769.rows part1769

/-- All rows of this module. -/
theorem region1757 : shared.Region MenuPage.config 1757 1773 0 2498 := to1771.rows part1771

end Domino.Motif.TreeChart
