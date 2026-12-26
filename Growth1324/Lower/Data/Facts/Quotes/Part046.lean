module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 2300 to 2310

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_2300_1 : blockOk 38 2300 1 = true := by decide +kernel
theorem rows_2301_1 : blockOk 38 2301 1 = true := by decide +kernel
theorem rows_2302_1 : blockOk 38 2302 1 = true := by decide +kernel
theorem rows_2303_1 : blockOk 38 2303 1 = true := by decide +kernel
theorem rows_2304_1 : blockOk 38 2304 1 = true := by decide +kernel
theorem rows_2305_1 : blockOk 38 2305 1 = true := by decide +kernel
theorem rows_2306_1 : blockOk 38 2306 1 = true := by decide +kernel
theorem rows_2307_1 : blockOk 38 2307 1 = true := by decide +kernel
theorem rows_2308_1 : blockOk 38 2308 1 = true := by decide +kernel
theorem rows_2309_1 : blockOk 38 2309 1 = true := by decide +kernel
theorem rows_2310_1 : blockOk 38 2310 1 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
