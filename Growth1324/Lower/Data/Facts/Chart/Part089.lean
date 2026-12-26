module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1725 to 1740 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1725 : rowsAt 1725 2 = true := by decide +kernel
theorem rows1727 : rowsAt 1727 2 = true := by decide +kernel
theorem rows1729 : rowsAt 1729 2 = true := by decide +kernel
theorem rows1731 : rowsAt 1731 2 = true := by decide +kernel
theorem rows1733 : rowsAt 1733 2 = true := by decide +kernel
theorem rows1735 : rowsAt 1735 2 = true := by decide +kernel
theorem rows1737 : rowsAt 1737 2 = true := by decide +kernel
theorem rows1739 : rowsAt 1739 2 = true := by decide +kernel

theorem part1725 : shared.Region MenuPage.config 1725 1727 0 2498 := region_at (by decide) rows1725 rfl
theorem part1727 : shared.Region MenuPage.config 1727 1729 0 2498 := region_at (by decide) rows1727 rfl
theorem part1729 : shared.Region MenuPage.config 1729 1731 0 2498 := region_at (by decide) rows1729 rfl
theorem part1731 : shared.Region MenuPage.config 1731 1733 0 2498 := region_at (by decide) rows1731 rfl
theorem part1733 : shared.Region MenuPage.config 1733 1735 0 2498 := region_at (by decide) rows1733 rfl
theorem part1735 : shared.Region MenuPage.config 1735 1737 0 2498 := region_at (by decide) rows1735 rfl
theorem part1737 : shared.Region MenuPage.config 1737 1739 0 2498 := region_at (by decide) rows1737 rfl
theorem part1739 : shared.Region MenuPage.config 1739 1741 0 2498 := region_at (by decide) rows1739 rfl

theorem to1729 : shared.Region MenuPage.config 1725 1729 0 2498 := part1725.rows part1727
theorem to1731 : shared.Region MenuPage.config 1725 1731 0 2498 := to1729.rows part1729
theorem to1733 : shared.Region MenuPage.config 1725 1733 0 2498 := to1731.rows part1731
theorem to1735 : shared.Region MenuPage.config 1725 1735 0 2498 := to1733.rows part1733
theorem to1737 : shared.Region MenuPage.config 1725 1737 0 2498 := to1735.rows part1735
theorem to1739 : shared.Region MenuPage.config 1725 1739 0 2498 := to1737.rows part1737

/-- All rows of this module. -/
theorem region1725 : shared.Region MenuPage.config 1725 1741 0 2498 := to1739.rows part1739

end Domino.Motif.TreeChart
