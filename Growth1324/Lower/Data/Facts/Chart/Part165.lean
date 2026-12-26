module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2941 to 2956 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2941 : rowsAt 2941 2 = true := by decide +kernel
theorem rows2943 : rowsAt 2943 2 = true := by decide +kernel
theorem rows2945 : rowsAt 2945 2 = true := by decide +kernel
theorem rows2947 : rowsAt 2947 2 = true := by decide +kernel
theorem rows2949 : rowsAt 2949 2 = true := by decide +kernel
theorem rows2951 : rowsAt 2951 2 = true := by decide +kernel
theorem rows2953 : rowsAt 2953 2 = true := by decide +kernel
theorem rows2955 : rowsAt 2955 2 = true := by decide +kernel

theorem part2941 : shared.Region MenuPage.config 2941 2943 0 2498 := region_at (by decide) rows2941 rfl
theorem part2943 : shared.Region MenuPage.config 2943 2945 0 2498 := region_at (by decide) rows2943 rfl
theorem part2945 : shared.Region MenuPage.config 2945 2947 0 2498 := region_at (by decide) rows2945 rfl
theorem part2947 : shared.Region MenuPage.config 2947 2949 0 2498 := region_at (by decide) rows2947 rfl
theorem part2949 : shared.Region MenuPage.config 2949 2951 0 2498 := region_at (by decide) rows2949 rfl
theorem part2951 : shared.Region MenuPage.config 2951 2953 0 2498 := region_at (by decide) rows2951 rfl
theorem part2953 : shared.Region MenuPage.config 2953 2955 0 2498 := region_at (by decide) rows2953 rfl
theorem part2955 : shared.Region MenuPage.config 2955 2957 0 2498 := region_at (by decide) rows2955 rfl

theorem to2945 : shared.Region MenuPage.config 2941 2945 0 2498 := part2941.rows part2943
theorem to2947 : shared.Region MenuPage.config 2941 2947 0 2498 := to2945.rows part2945
theorem to2949 : shared.Region MenuPage.config 2941 2949 0 2498 := to2947.rows part2947
theorem to2951 : shared.Region MenuPage.config 2941 2951 0 2498 := to2949.rows part2949
theorem to2953 : shared.Region MenuPage.config 2941 2953 0 2498 := to2951.rows part2951
theorem to2955 : shared.Region MenuPage.config 2941 2955 0 2498 := to2953.rows part2953

/-- All rows of this module. -/
theorem region2941 : shared.Region MenuPage.config 2941 2957 0 2498 := to2955.rows part2955

end Domino.Motif.TreeChart
