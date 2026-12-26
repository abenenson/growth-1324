module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1709 to 1724 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1709 : rowsAt 1709 2 = true := by decide +kernel
theorem rows1711 : rowsAt 1711 2 = true := by decide +kernel
theorem rows1713 : rowsAt 1713 2 = true := by decide +kernel
theorem rows1715 : rowsAt 1715 2 = true := by decide +kernel
theorem rows1717 : rowsAt 1717 2 = true := by decide +kernel
theorem rows1719 : rowsAt 1719 2 = true := by decide +kernel
theorem rows1721 : rowsAt 1721 2 = true := by decide +kernel
theorem rows1723 : rowsAt 1723 2 = true := by decide +kernel

theorem part1709 : shared.Region MenuPage.config 1709 1711 0 2498 := region_at (by decide) rows1709 rfl
theorem part1711 : shared.Region MenuPage.config 1711 1713 0 2498 := region_at (by decide) rows1711 rfl
theorem part1713 : shared.Region MenuPage.config 1713 1715 0 2498 := region_at (by decide) rows1713 rfl
theorem part1715 : shared.Region MenuPage.config 1715 1717 0 2498 := region_at (by decide) rows1715 rfl
theorem part1717 : shared.Region MenuPage.config 1717 1719 0 2498 := region_at (by decide) rows1717 rfl
theorem part1719 : shared.Region MenuPage.config 1719 1721 0 2498 := region_at (by decide) rows1719 rfl
theorem part1721 : shared.Region MenuPage.config 1721 1723 0 2498 := region_at (by decide) rows1721 rfl
theorem part1723 : shared.Region MenuPage.config 1723 1725 0 2498 := region_at (by decide) rows1723 rfl

theorem to1713 : shared.Region MenuPage.config 1709 1713 0 2498 := part1709.rows part1711
theorem to1715 : shared.Region MenuPage.config 1709 1715 0 2498 := to1713.rows part1713
theorem to1717 : shared.Region MenuPage.config 1709 1717 0 2498 := to1715.rows part1715
theorem to1719 : shared.Region MenuPage.config 1709 1719 0 2498 := to1717.rows part1717
theorem to1721 : shared.Region MenuPage.config 1709 1721 0 2498 := to1719.rows part1719
theorem to1723 : shared.Region MenuPage.config 1709 1723 0 2498 := to1721.rows part1721

/-- All rows of this module. -/
theorem region1709 : shared.Region MenuPage.config 1709 1725 0 2498 := to1723.rows part1723

end Domino.Motif.TreeChart
