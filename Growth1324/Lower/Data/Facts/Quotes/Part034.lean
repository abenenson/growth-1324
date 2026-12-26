module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 2144 to 2160

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_2144_1 : blockOk 35 2144 1 = true := by decide +kernel
theorem rows_2145_1 : blockOk 35 2145 1 = true := by decide +kernel
theorem rows_2146_2 : blockOk 35 2146 2 = true := by decide +kernel
theorem rows_2148_1 : blockOk 35 2148 1 = true := by decide +kernel
theorem rows_2149_1 : blockOk 35 2149 1 = true := by decide +kernel
theorem rows_2150_1 : blockOk 35 2150 1 = true := by decide +kernel
theorem rows_2151_1 : blockOk 35 2151 1 = true := by decide +kernel
theorem rows_2152_1 : blockOk 35 2152 1 = true := by decide +kernel
theorem rows_2153_1 : blockOk 35 2153 1 = true := by decide +kernel
theorem rows_2154_1 : blockOk 35 2154 1 = true := by decide +kernel
theorem rows_2155_1 : blockOk 35 2155 1 = true := by decide +kernel
theorem rows_2156_1 : blockOk 35 2156 1 = true := by decide +kernel
theorem rows_2157_1 : blockOk 35 2157 1 = true := by decide +kernel
theorem rows_2158_2 : blockOk 35 2158 2 = true := by decide +kernel
theorem rows_2160_1 : blockOk 35 2160 1 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
