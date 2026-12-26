module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 2126 to 2143

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_2126_2 : blockOk 35 2126 2 = true := by decide +kernel
theorem rows_2128_2 : blockOk 35 2128 2 = true := by decide +kernel
theorem rows_2130_1 : blockOk 35 2130 1 = true := by decide +kernel
theorem rows_2131_2 : blockOk 35 2131 2 = true := by decide +kernel
theorem rows_2133_2 : blockOk 35 2133 2 = true := by decide +kernel
theorem rows_2135_2 : blockOk 35 2135 2 = true := by decide +kernel
theorem rows_2137_1 : blockOk 35 2137 1 = true := by decide +kernel
theorem rows_2138_1 : blockOk 35 2138 1 = true := by decide +kernel
theorem rows_2139_1 : blockOk 35 2139 1 = true := by decide +kernel
theorem rows_2140_1 : blockOk 35 2140 1 = true := by decide +kernel
theorem rows_2141_1 : blockOk 35 2141 1 = true := by decide +kernel
theorem rows_2142_1 : blockOk 35 2142 1 = true := by decide +kernel
theorem rows_2143_1 : blockOk 35 2143 1 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
