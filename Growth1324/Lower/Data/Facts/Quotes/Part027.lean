module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1991 to 2013

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1991_2 : blockOk 33 1991 2 = true := by decide +kernel
theorem rows_1993_2 : blockOk 33 1993 2 = true := by decide +kernel
theorem rows_1995_2 : blockOk 33 1995 2 = true := by decide +kernel
theorem rows_1997_2 : blockOk 33 1997 2 = true := by decide +kernel
theorem rows_1999_2 : blockOk 33 1999 2 = true := by decide +kernel
theorem rows_2001_2 : blockOk 33 2001 2 = true := by decide +kernel
theorem rows_2003_2 : blockOk 33 2003 2 = true := by decide +kernel
theorem rows_2005_2 : blockOk 33 2005 2 = true := by decide +kernel
theorem rows_2007_1 : blockOk 33 2007 1 = true := by decide +kernel
theorem rows_2008_2 : blockOk 33 2008 2 = true := by decide +kernel
theorem rows_2010_2 : blockOk 33 2010 2 = true := by decide +kernel
theorem rows_2012_2 : blockOk 33 2012 2 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
