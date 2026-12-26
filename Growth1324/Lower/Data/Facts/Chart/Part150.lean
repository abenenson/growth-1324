module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2701 to 2716 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2701 : rowsAt 2701 2 = true := by decide +kernel
theorem rows2703 : rowsAt 2703 2 = true := by decide +kernel
theorem rows2705 : rowsAt 2705 2 = true := by decide +kernel
theorem rows2707 : rowsAt 2707 2 = true := by decide +kernel
theorem rows2709 : rowsAt 2709 2 = true := by decide +kernel
theorem rows2711 : rowsAt 2711 2 = true := by decide +kernel
theorem rows2713 : rowsAt 2713 2 = true := by decide +kernel
theorem rows2715 : rowsAt 2715 2 = true := by decide +kernel

theorem part2701 : shared.Region MenuPage.config 2701 2703 0 2498 := region_at (by decide) rows2701 rfl
theorem part2703 : shared.Region MenuPage.config 2703 2705 0 2498 := region_at (by decide) rows2703 rfl
theorem part2705 : shared.Region MenuPage.config 2705 2707 0 2498 := region_at (by decide) rows2705 rfl
theorem part2707 : shared.Region MenuPage.config 2707 2709 0 2498 := region_at (by decide) rows2707 rfl
theorem part2709 : shared.Region MenuPage.config 2709 2711 0 2498 := region_at (by decide) rows2709 rfl
theorem part2711 : shared.Region MenuPage.config 2711 2713 0 2498 := region_at (by decide) rows2711 rfl
theorem part2713 : shared.Region MenuPage.config 2713 2715 0 2498 := region_at (by decide) rows2713 rfl
theorem part2715 : shared.Region MenuPage.config 2715 2717 0 2498 := region_at (by decide) rows2715 rfl

theorem to2705 : shared.Region MenuPage.config 2701 2705 0 2498 := part2701.rows part2703
theorem to2707 : shared.Region MenuPage.config 2701 2707 0 2498 := to2705.rows part2705
theorem to2709 : shared.Region MenuPage.config 2701 2709 0 2498 := to2707.rows part2707
theorem to2711 : shared.Region MenuPage.config 2701 2711 0 2498 := to2709.rows part2709
theorem to2713 : shared.Region MenuPage.config 2701 2713 0 2498 := to2711.rows part2711
theorem to2715 : shared.Region MenuPage.config 2701 2715 0 2498 := to2713.rows part2713

/-- All rows of this module. -/
theorem region2701 : shared.Region MenuPage.config 2701 2717 0 2498 := to2715.rows part2715

end Domino.Motif.TreeChart
