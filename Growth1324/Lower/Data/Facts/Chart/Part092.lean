module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1773 to 1788 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1773 : rowsAt 1773 2 = true := by decide +kernel
theorem rows1775 : rowsAt 1775 2 = true := by decide +kernel
theorem rows1777 : rowsAt 1777 2 = true := by decide +kernel
theorem rows1779 : rowsAt 1779 2 = true := by decide +kernel
theorem rows1781 : rowsAt 1781 2 = true := by decide +kernel
theorem rows1783 : rowsAt 1783 2 = true := by decide +kernel
theorem rows1785 : rowsAt 1785 2 = true := by decide +kernel
theorem rows1787 : rowsAt 1787 2 = true := by decide +kernel

theorem part1773 : shared.Region MenuPage.config 1773 1775 0 2498 := region_at (by decide) rows1773 rfl
theorem part1775 : shared.Region MenuPage.config 1775 1777 0 2498 := region_at (by decide) rows1775 rfl
theorem part1777 : shared.Region MenuPage.config 1777 1779 0 2498 := region_at (by decide) rows1777 rfl
theorem part1779 : shared.Region MenuPage.config 1779 1781 0 2498 := region_at (by decide) rows1779 rfl
theorem part1781 : shared.Region MenuPage.config 1781 1783 0 2498 := region_at (by decide) rows1781 rfl
theorem part1783 : shared.Region MenuPage.config 1783 1785 0 2498 := region_at (by decide) rows1783 rfl
theorem part1785 : shared.Region MenuPage.config 1785 1787 0 2498 := region_at (by decide) rows1785 rfl
theorem part1787 : shared.Region MenuPage.config 1787 1789 0 2498 := region_at (by decide) rows1787 rfl

theorem to1777 : shared.Region MenuPage.config 1773 1777 0 2498 := part1773.rows part1775
theorem to1779 : shared.Region MenuPage.config 1773 1779 0 2498 := to1777.rows part1777
theorem to1781 : shared.Region MenuPage.config 1773 1781 0 2498 := to1779.rows part1779
theorem to1783 : shared.Region MenuPage.config 1773 1783 0 2498 := to1781.rows part1781
theorem to1785 : shared.Region MenuPage.config 1773 1785 0 2498 := to1783.rows part1783
theorem to1787 : shared.Region MenuPage.config 1773 1787 0 2498 := to1785.rows part1785

/-- All rows of this module. -/
theorem region1773 : shared.Region MenuPage.config 1773 1789 0 2498 := to1787.rows part1787

end Domino.Motif.TreeChart
