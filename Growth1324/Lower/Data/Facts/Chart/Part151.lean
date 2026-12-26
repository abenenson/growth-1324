module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2717 to 2732 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2717 : rowsAt 2717 2 = true := by decide +kernel
theorem rows2719 : rowsAt 2719 2 = true := by decide +kernel
theorem rows2721 : rowsAt 2721 2 = true := by decide +kernel
theorem rows2723 : rowsAt 2723 2 = true := by decide +kernel
theorem rows2725 : rowsAt 2725 2 = true := by decide +kernel
theorem rows2727 : rowsAt 2727 2 = true := by decide +kernel
theorem rows2729 : rowsAt 2729 2 = true := by decide +kernel
theorem rows2731 : rowsAt 2731 2 = true := by decide +kernel

theorem part2717 : shared.Region MenuPage.config 2717 2719 0 2498 := region_at (by decide) rows2717 rfl
theorem part2719 : shared.Region MenuPage.config 2719 2721 0 2498 := region_at (by decide) rows2719 rfl
theorem part2721 : shared.Region MenuPage.config 2721 2723 0 2498 := region_at (by decide) rows2721 rfl
theorem part2723 : shared.Region MenuPage.config 2723 2725 0 2498 := region_at (by decide) rows2723 rfl
theorem part2725 : shared.Region MenuPage.config 2725 2727 0 2498 := region_at (by decide) rows2725 rfl
theorem part2727 : shared.Region MenuPage.config 2727 2729 0 2498 := region_at (by decide) rows2727 rfl
theorem part2729 : shared.Region MenuPage.config 2729 2731 0 2498 := region_at (by decide) rows2729 rfl
theorem part2731 : shared.Region MenuPage.config 2731 2733 0 2498 := region_at (by decide) rows2731 rfl

theorem to2721 : shared.Region MenuPage.config 2717 2721 0 2498 := part2717.rows part2719
theorem to2723 : shared.Region MenuPage.config 2717 2723 0 2498 := to2721.rows part2721
theorem to2725 : shared.Region MenuPage.config 2717 2725 0 2498 := to2723.rows part2723
theorem to2727 : shared.Region MenuPage.config 2717 2727 0 2498 := to2725.rows part2725
theorem to2729 : shared.Region MenuPage.config 2717 2729 0 2498 := to2727.rows part2727
theorem to2731 : shared.Region MenuPage.config 2717 2731 0 2498 := to2729.rows part2729

/-- All rows of this module. -/
theorem region2717 : shared.Region MenuPage.config 2717 2733 0 2498 := to2731.rows part2731

end Domino.Motif.TreeChart
