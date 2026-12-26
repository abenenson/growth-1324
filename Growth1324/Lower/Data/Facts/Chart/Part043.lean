module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 989 to 1004 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows989 : rowsAt 989 2 = true := by decide +kernel
theorem rows991 : rowsAt 991 2 = true := by decide +kernel
theorem rows993 : rowsAt 993 2 = true := by decide +kernel
theorem rows995 : rowsAt 995 2 = true := by decide +kernel
theorem rows997 : rowsAt 997 2 = true := by decide +kernel
theorem rows999 : rowsAt 999 2 = true := by decide +kernel
theorem rows1001 : rowsAt 1001 2 = true := by decide +kernel
theorem rows1003 : rowsAt 1003 2 = true := by decide +kernel

theorem part989 : shared.Region MenuPage.config 989 991 0 2498 := region_at (by decide) rows989 rfl
theorem part991 : shared.Region MenuPage.config 991 993 0 2498 := region_at (by decide) rows991 rfl
theorem part993 : shared.Region MenuPage.config 993 995 0 2498 := region_at (by decide) rows993 rfl
theorem part995 : shared.Region MenuPage.config 995 997 0 2498 := region_at (by decide) rows995 rfl
theorem part997 : shared.Region MenuPage.config 997 999 0 2498 := region_at (by decide) rows997 rfl
theorem part999 : shared.Region MenuPage.config 999 1001 0 2498 := region_at (by decide) rows999 rfl
theorem part1001 : shared.Region MenuPage.config 1001 1003 0 2498 := region_at (by decide) rows1001 rfl
theorem part1003 : shared.Region MenuPage.config 1003 1005 0 2498 := region_at (by decide) rows1003 rfl

theorem to993 : shared.Region MenuPage.config 989 993 0 2498 := part989.rows part991
theorem to995 : shared.Region MenuPage.config 989 995 0 2498 := to993.rows part993
theorem to997 : shared.Region MenuPage.config 989 997 0 2498 := to995.rows part995
theorem to999 : shared.Region MenuPage.config 989 999 0 2498 := to997.rows part997
theorem to1001 : shared.Region MenuPage.config 989 1001 0 2498 := to999.rows part999
theorem to1003 : shared.Region MenuPage.config 989 1003 0 2498 := to1001.rows part1001

/-- All rows of this module. -/
theorem region989 : shared.Region MenuPage.config 989 1005 0 2498 := to1003.rows part1003

end Domino.Motif.TreeChart
