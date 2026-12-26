module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2925 to 2940 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2925 : rowsAt 2925 2 = true := by decide +kernel
theorem rows2927 : rowsAt 2927 2 = true := by decide +kernel
theorem rows2929 : rowsAt 2929 2 = true := by decide +kernel
theorem rows2931 : rowsAt 2931 2 = true := by decide +kernel
theorem rows2933 : rowsAt 2933 2 = true := by decide +kernel
theorem rows2935 : rowsAt 2935 2 = true := by decide +kernel
theorem rows2937 : rowsAt 2937 2 = true := by decide +kernel
theorem rows2939 : rowsAt 2939 2 = true := by decide +kernel

theorem part2925 : shared.Region MenuPage.config 2925 2927 0 2498 := region_at (by decide) rows2925 rfl
theorem part2927 : shared.Region MenuPage.config 2927 2929 0 2498 := region_at (by decide) rows2927 rfl
theorem part2929 : shared.Region MenuPage.config 2929 2931 0 2498 := region_at (by decide) rows2929 rfl
theorem part2931 : shared.Region MenuPage.config 2931 2933 0 2498 := region_at (by decide) rows2931 rfl
theorem part2933 : shared.Region MenuPage.config 2933 2935 0 2498 := region_at (by decide) rows2933 rfl
theorem part2935 : shared.Region MenuPage.config 2935 2937 0 2498 := region_at (by decide) rows2935 rfl
theorem part2937 : shared.Region MenuPage.config 2937 2939 0 2498 := region_at (by decide) rows2937 rfl
theorem part2939 : shared.Region MenuPage.config 2939 2941 0 2498 := region_at (by decide) rows2939 rfl

theorem to2929 : shared.Region MenuPage.config 2925 2929 0 2498 := part2925.rows part2927
theorem to2931 : shared.Region MenuPage.config 2925 2931 0 2498 := to2929.rows part2929
theorem to2933 : shared.Region MenuPage.config 2925 2933 0 2498 := to2931.rows part2931
theorem to2935 : shared.Region MenuPage.config 2925 2935 0 2498 := to2933.rows part2933
theorem to2937 : shared.Region MenuPage.config 2925 2937 0 2498 := to2935.rows part2935
theorem to2939 : shared.Region MenuPage.config 2925 2939 0 2498 := to2937.rows part2937

/-- All rows of this module. -/
theorem region2925 : shared.Region MenuPage.config 2925 2941 0 2498 := to2939.rows part2939

end Domino.Motif.TreeChart
