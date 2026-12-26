module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1871 to 1894

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1871_2 : blockOk 31 1871 2 = true := by decide +kernel
theorem rows_1873_2 : blockOk 31 1873 2 = true := by decide +kernel
theorem rows_1875_2 : blockOk 31 1875 2 = true := by decide +kernel
theorem rows_1877_2 : blockOk 31 1877 2 = true := by decide +kernel
theorem rows_1879_2 : blockOk 31 1879 2 = true := by decide +kernel
theorem rows_1881_2 : blockOk 31 1881 2 = true := by decide +kernel
theorem rows_1883_2 : blockOk 31 1883 2 = true := by decide +kernel
theorem rows_1885_2 : blockOk 31 1885 2 = true := by decide +kernel
theorem rows_1887_2 : blockOk 31 1887 2 = true := by decide +kernel
theorem rows_1889_2 : blockOk 31 1889 2 = true := by decide +kernel
theorem rows_1891_2 : blockOk 31 1891 2 = true := by decide +kernel
theorem rows_1893_2 : blockOk 31 1893 2 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
