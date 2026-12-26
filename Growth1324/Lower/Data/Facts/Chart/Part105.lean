module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1981 to 1996 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1981 : rowsAt 1981 2 = true := by decide +kernel
theorem rows1983 : rowsAt 1983 2 = true := by decide +kernel
theorem rows1985 : rowsAt 1985 2 = true := by decide +kernel
theorem rows1987 : rowsAt 1987 2 = true := by decide +kernel
theorem rows1989 : rowsAt 1989 2 = true := by decide +kernel
theorem rows1991 : rowsAt 1991 2 = true := by decide +kernel
theorem rows1993 : rowsAt 1993 2 = true := by decide +kernel
theorem rows1995 : rowsAt 1995 2 = true := by decide +kernel

theorem part1981 : shared.Region MenuPage.config 1981 1983 0 2498 := region_at (by decide) rows1981 rfl
theorem part1983 : shared.Region MenuPage.config 1983 1985 0 2498 := region_at (by decide) rows1983 rfl
theorem part1985 : shared.Region MenuPage.config 1985 1987 0 2498 := region_at (by decide) rows1985 rfl
theorem part1987 : shared.Region MenuPage.config 1987 1989 0 2498 := region_at (by decide) rows1987 rfl
theorem part1989 : shared.Region MenuPage.config 1989 1991 0 2498 := region_at (by decide) rows1989 rfl
theorem part1991 : shared.Region MenuPage.config 1991 1993 0 2498 := region_at (by decide) rows1991 rfl
theorem part1993 : shared.Region MenuPage.config 1993 1995 0 2498 := region_at (by decide) rows1993 rfl
theorem part1995 : shared.Region MenuPage.config 1995 1997 0 2498 := region_at (by decide) rows1995 rfl

theorem to1985 : shared.Region MenuPage.config 1981 1985 0 2498 := part1981.rows part1983
theorem to1987 : shared.Region MenuPage.config 1981 1987 0 2498 := to1985.rows part1985
theorem to1989 : shared.Region MenuPage.config 1981 1989 0 2498 := to1987.rows part1987
theorem to1991 : shared.Region MenuPage.config 1981 1991 0 2498 := to1989.rows part1989
theorem to1993 : shared.Region MenuPage.config 1981 1993 0 2498 := to1991.rows part1991
theorem to1995 : shared.Region MenuPage.config 1981 1995 0 2498 := to1993.rows part1993

/-- All rows of this module. -/
theorem region1981 : shared.Region MenuPage.config 1981 1997 0 2498 := to1995.rows part1995

end Domino.Motif.TreeChart
