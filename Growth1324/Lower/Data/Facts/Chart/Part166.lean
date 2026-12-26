module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2957 to 2972 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2957 : rowsAt 2957 2 = true := by decide +kernel
theorem rows2959 : rowsAt 2959 2 = true := by decide +kernel
theorem rows2961 : rowsAt 2961 2 = true := by decide +kernel
theorem rows2963 : rowsAt 2963 2 = true := by decide +kernel
theorem rows2965 : rowsAt 2965 2 = true := by decide +kernel
theorem rows2967 : rowsAt 2967 2 = true := by decide +kernel
theorem rows2969 : rowsAt 2969 2 = true := by decide +kernel
theorem rows2971 : rowsAt 2971 2 = true := by decide +kernel

theorem part2957 : shared.Region MenuPage.config 2957 2959 0 2498 := region_at (by decide) rows2957 rfl
theorem part2959 : shared.Region MenuPage.config 2959 2961 0 2498 := region_at (by decide) rows2959 rfl
theorem part2961 : shared.Region MenuPage.config 2961 2963 0 2498 := region_at (by decide) rows2961 rfl
theorem part2963 : shared.Region MenuPage.config 2963 2965 0 2498 := region_at (by decide) rows2963 rfl
theorem part2965 : shared.Region MenuPage.config 2965 2967 0 2498 := region_at (by decide) rows2965 rfl
theorem part2967 : shared.Region MenuPage.config 2967 2969 0 2498 := region_at (by decide) rows2967 rfl
theorem part2969 : shared.Region MenuPage.config 2969 2971 0 2498 := region_at (by decide) rows2969 rfl
theorem part2971 : shared.Region MenuPage.config 2971 2973 0 2498 := region_at (by decide) rows2971 rfl

theorem to2961 : shared.Region MenuPage.config 2957 2961 0 2498 := part2957.rows part2959
theorem to2963 : shared.Region MenuPage.config 2957 2963 0 2498 := to2961.rows part2961
theorem to2965 : shared.Region MenuPage.config 2957 2965 0 2498 := to2963.rows part2963
theorem to2967 : shared.Region MenuPage.config 2957 2967 0 2498 := to2965.rows part2965
theorem to2969 : shared.Region MenuPage.config 2957 2969 0 2498 := to2967.rows part2967
theorem to2971 : shared.Region MenuPage.config 2957 2971 0 2498 := to2969.rows part2969

/-- All rows of this module. -/
theorem region2957 : shared.Region MenuPage.config 2957 2973 0 2498 := to2971.rows part2971

end Domino.Motif.TreeChart
