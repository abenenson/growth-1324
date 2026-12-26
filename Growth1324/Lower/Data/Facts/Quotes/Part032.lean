module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 2104 to 2125

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_2104_2 : blockOk 34 2104 2 = true := by decide +kernel
theorem rows_2106_2 : blockOk 34 2106 2 = true := by decide +kernel
theorem rows_2108_2 : blockOk 35 2108 2 = true := by decide +kernel
theorem rows_2110_2 : blockOk 35 2110 2 = true := by decide +kernel
theorem rows_2112_2 : blockOk 35 2112 2 = true := by decide +kernel
theorem rows_2114_2 : blockOk 35 2114 2 = true := by decide +kernel
theorem rows_2116_2 : blockOk 35 2116 2 = true := by decide +kernel
theorem rows_2118_2 : blockOk 35 2118 2 = true := by decide +kernel
theorem rows_2120_2 : blockOk 35 2120 2 = true := by decide +kernel
theorem rows_2122_2 : blockOk 35 2122 2 = true := by decide +kernel
theorem rows_2124_2 : blockOk 35 2124 2 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
