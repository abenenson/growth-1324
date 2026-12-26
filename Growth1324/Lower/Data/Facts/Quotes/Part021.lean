module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1846 to 1870

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1846_2 : blockOk 30 1846 2 = true := by decide +kernel
theorem rows_1848_2 : blockOk 30 1848 2 = true := by decide +kernel
theorem rows_1850_2 : blockOk 30 1850 2 = true := by decide +kernel
theorem rows_1852_2 : blockOk 30 1852 2 = true := by decide +kernel
theorem rows_1854_2 : blockOk 30 1854 2 = true := by decide +kernel
theorem rows_1856_2 : blockOk 31 1856 2 = true := by decide +kernel
theorem rows_1858_2 : blockOk 31 1858 2 = true := by decide +kernel
theorem rows_1860_2 : blockOk 31 1860 2 = true := by decide +kernel
theorem rows_1862_2 : blockOk 31 1862 2 = true := by decide +kernel
theorem rows_1864_1 : blockOk 31 1864 1 = true := by decide +kernel
theorem rows_1865_2 : blockOk 31 1865 2 = true := by decide +kernel
theorem rows_1867_2 : blockOk 31 1867 2 = true := by decide +kernel
theorem rows_1869_2 : blockOk 31 1869 2 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
