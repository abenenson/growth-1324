module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2909 to 2924 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2909 : rowsAt 2909 2 = true := by decide +kernel
theorem rows2911 : rowsAt 2911 2 = true := by decide +kernel
theorem rows2913 : rowsAt 2913 2 = true := by decide +kernel
theorem rows2915 : rowsAt 2915 2 = true := by decide +kernel
theorem rows2917 : rowsAt 2917 2 = true := by decide +kernel
theorem rows2919 : rowsAt 2919 2 = true := by decide +kernel
theorem rows2921 : rowsAt 2921 2 = true := by decide +kernel
theorem rows2923 : rowsAt 2923 2 = true := by decide +kernel

theorem part2909 : shared.Region MenuPage.config 2909 2911 0 2498 := region_at (by decide) rows2909 rfl
theorem part2911 : shared.Region MenuPage.config 2911 2913 0 2498 := region_at (by decide) rows2911 rfl
theorem part2913 : shared.Region MenuPage.config 2913 2915 0 2498 := region_at (by decide) rows2913 rfl
theorem part2915 : shared.Region MenuPage.config 2915 2917 0 2498 := region_at (by decide) rows2915 rfl
theorem part2917 : shared.Region MenuPage.config 2917 2919 0 2498 := region_at (by decide) rows2917 rfl
theorem part2919 : shared.Region MenuPage.config 2919 2921 0 2498 := region_at (by decide) rows2919 rfl
theorem part2921 : shared.Region MenuPage.config 2921 2923 0 2498 := region_at (by decide) rows2921 rfl
theorem part2923 : shared.Region MenuPage.config 2923 2925 0 2498 := region_at (by decide) rows2923 rfl

theorem to2913 : shared.Region MenuPage.config 2909 2913 0 2498 := part2909.rows part2911
theorem to2915 : shared.Region MenuPage.config 2909 2915 0 2498 := to2913.rows part2913
theorem to2917 : shared.Region MenuPage.config 2909 2917 0 2498 := to2915.rows part2915
theorem to2919 : shared.Region MenuPage.config 2909 2919 0 2498 := to2917.rows part2917
theorem to2921 : shared.Region MenuPage.config 2909 2921 0 2498 := to2919.rows part2919
theorem to2923 : shared.Region MenuPage.config 2909 2923 0 2498 := to2921.rows part2921

/-- All rows of this module. -/
theorem region2909 : shared.Region MenuPage.config 2909 2925 0 2498 := to2923.rows part2923

end Domino.Motif.TreeChart
