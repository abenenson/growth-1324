module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 2161 to 2175

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_2161_1 : blockOk 35 2161 1 = true := by decide +kernel
theorem rows_2162_1 : blockOk 35 2162 1 = true := by decide +kernel
theorem rows_2163_1 : blockOk 35 2163 1 = true := by decide +kernel
theorem rows_2164_1 : blockOk 35 2164 1 = true := by decide +kernel
theorem rows_2165_2 : blockOk 35 2165 2 = true := by decide +kernel
theorem rows_2167_1 : blockOk 36 2167 1 = true := by decide +kernel
theorem rows_2168_1 : blockOk 36 2168 1 = true := by decide +kernel
theorem rows_2169_1 : blockOk 36 2169 1 = true := by decide +kernel
theorem rows_2170_1 : blockOk 36 2170 1 = true := by decide +kernel
theorem rows_2171_1 : blockOk 36 2171 1 = true := by decide +kernel
theorem rows_2172_1 : blockOk 36 2172 1 = true := by decide +kernel
theorem rows_2173_1 : blockOk 36 2173 1 = true := by decide +kernel
theorem rows_2174_1 : blockOk 36 2174 1 = true := by decide +kernel
theorem rows_2175_1 : blockOk 36 2175 1 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
