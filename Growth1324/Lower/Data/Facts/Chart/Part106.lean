module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange

/-! # The rows 1997 to 2012 of the shared chart in all columns -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart

theorem rows1997 : rowsAt 1997 2 = true := by decide +kernel
theorem rows1999 : rowsAt 1999 2 = true := by decide +kernel
theorem rows2001 : rowsAt 2001 2 = true := by decide +kernel
theorem rows2003 : rowsAt 2003 2 = true := by decide +kernel
theorem rows2005 : rowsAt 2005 2 = true := by decide +kernel
theorem rows2007 : rowsAt 2007 2 = true := by decide +kernel
theorem rows2009 : rowsAt 2009 2 = true := by decide +kernel
theorem rows2011 : rowsAt 2011 2 = true := by decide +kernel

theorem part1997 : shared.Region MenuPage.config 1997 1999 0 2498 := region_at (by decide) rows1997 rfl
theorem part1999 : shared.Region MenuPage.config 1999 2001 0 2498 := region_at (by decide) rows1999 rfl
theorem part2001 : shared.Region MenuPage.config 2001 2003 0 2498 := region_at (by decide) rows2001 rfl
theorem part2003 : shared.Region MenuPage.config 2003 2005 0 2498 := region_at (by decide) rows2003 rfl
theorem part2005 : shared.Region MenuPage.config 2005 2007 0 2498 := region_at (by decide) rows2005 rfl
theorem part2007 : shared.Region MenuPage.config 2007 2009 0 2498 := region_at (by decide) rows2007 rfl
theorem part2009 : shared.Region MenuPage.config 2009 2011 0 2498 := region_at (by decide) rows2009 rfl
theorem part2011 : shared.Region MenuPage.config 2011 2013 0 2498 := region_at (by decide) rows2011 rfl

theorem to2001 : shared.Region MenuPage.config 1997 2001 0 2498 := part1997.rows part1999
theorem to2003 : shared.Region MenuPage.config 1997 2003 0 2498 := to2001.rows part2001
theorem to2005 : shared.Region MenuPage.config 1997 2005 0 2498 := to2003.rows part2003
theorem to2007 : shared.Region MenuPage.config 1997 2007 0 2498 := to2005.rows part2005
theorem to2009 : shared.Region MenuPage.config 1997 2009 0 2498 := to2007.rows part2007
theorem to2011 : shared.Region MenuPage.config 1997 2011 0 2498 := to2009.rows part2009

/-- All rows of this module. -/
theorem region1997 : shared.Region MenuPage.config 1997 2013 0 2498 := to2011.rows part2011

end Domino.Motif.TreeChart
