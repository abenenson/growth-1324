module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 2989 to 3004 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows2989 : rowsAt 2989 2 = true := by decide +kernel
theorem rows2991 : rowsAt 2991 2 = true := by decide +kernel
theorem rows2993 : rowsAt 2993 2 = true := by decide +kernel
theorem rows2995 : rowsAt 2995 2 = true := by decide +kernel
theorem rows2997 : rowsAt 2997 2 = true := by decide +kernel
theorem rows2999 : rowsAt 2999 2 = true := by decide +kernel
theorem rows3001 : rowsAt 3001 2 = true := by decide +kernel
theorem rows3003 : rowsAt 3003 2 = true := by decide +kernel

theorem part2989 : shared.Region MenuPage.config 2989 2991 0 2498 := region_at (by decide) rows2989 rfl
theorem part2991 : shared.Region MenuPage.config 2991 2993 0 2498 := region_at (by decide) rows2991 rfl
theorem part2993 : shared.Region MenuPage.config 2993 2995 0 2498 := region_at (by decide) rows2993 rfl
theorem part2995 : shared.Region MenuPage.config 2995 2997 0 2498 := region_at (by decide) rows2995 rfl
theorem part2997 : shared.Region MenuPage.config 2997 2999 0 2498 := region_at (by decide) rows2997 rfl
theorem part2999 : shared.Region MenuPage.config 2999 3001 0 2498 := region_at (by decide) rows2999 rfl
theorem part3001 : shared.Region MenuPage.config 3001 3003 0 2498 := region_at (by decide) rows3001 rfl
theorem part3003 : shared.Region MenuPage.config 3003 3005 0 2498 := region_at (by decide) rows3003 rfl

theorem to2993 : shared.Region MenuPage.config 2989 2993 0 2498 := part2989.rows part2991
theorem to2995 : shared.Region MenuPage.config 2989 2995 0 2498 := to2993.rows part2993
theorem to2997 : shared.Region MenuPage.config 2989 2997 0 2498 := to2995.rows part2995
theorem to2999 : shared.Region MenuPage.config 2989 2999 0 2498 := to2997.rows part2997
theorem to3001 : shared.Region MenuPage.config 2989 3001 0 2498 := to2999.rows part2999
theorem to3003 : shared.Region MenuPage.config 2989 3003 0 2498 := to3001.rows part3001

/-- All rows of this module. -/
theorem region2989 : shared.Region MenuPage.config 2989 3005 0 2498 := to3003.rows part3003

end Domino.Motif.TreeChart
