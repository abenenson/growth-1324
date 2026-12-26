module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2669 to 2684 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2669 : rowsAt 2669 2 = true := by decide +kernel
theorem rows2671 : rowsAt 2671 2 = true := by decide +kernel
theorem rows2673 : rowsAt 2673 2 = true := by decide +kernel
theorem rows2675 : rowsAt 2675 2 = true := by decide +kernel
theorem rows2677 : rowsAt 2677 2 = true := by decide +kernel
theorem rows2679 : rowsAt 2679 2 = true := by decide +kernel
theorem rows2681 : rowsAt 2681 2 = true := by decide +kernel
theorem rows2683 : rowsAt 2683 2 = true := by decide +kernel

theorem part2669 : shared.Region MenuPage.config 2669 2671 0 2498 := region_at (by decide) rows2669 rfl
theorem part2671 : shared.Region MenuPage.config 2671 2673 0 2498 := region_at (by decide) rows2671 rfl
theorem part2673 : shared.Region MenuPage.config 2673 2675 0 2498 := region_at (by decide) rows2673 rfl
theorem part2675 : shared.Region MenuPage.config 2675 2677 0 2498 := region_at (by decide) rows2675 rfl
theorem part2677 : shared.Region MenuPage.config 2677 2679 0 2498 := region_at (by decide) rows2677 rfl
theorem part2679 : shared.Region MenuPage.config 2679 2681 0 2498 := region_at (by decide) rows2679 rfl
theorem part2681 : shared.Region MenuPage.config 2681 2683 0 2498 := region_at (by decide) rows2681 rfl
theorem part2683 : shared.Region MenuPage.config 2683 2685 0 2498 := region_at (by decide) rows2683 rfl

theorem to2673 : shared.Region MenuPage.config 2669 2673 0 2498 := part2669.rows part2671
theorem to2675 : shared.Region MenuPage.config 2669 2675 0 2498 := to2673.rows part2673
theorem to2677 : shared.Region MenuPage.config 2669 2677 0 2498 := to2675.rows part2675
theorem to2679 : shared.Region MenuPage.config 2669 2679 0 2498 := to2677.rows part2677
theorem to2681 : shared.Region MenuPage.config 2669 2681 0 2498 := to2679.rows part2679
theorem to2683 : shared.Region MenuPage.config 2669 2683 0 2498 := to2681.rows part2681

/-- All rows of this module. -/
theorem region2669 : shared.Region MenuPage.config 2669 2685 0 2498 := to2683.rows part2683

end Domino.Motif.TreeChart
