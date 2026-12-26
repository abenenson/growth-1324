module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 2353 to 2362

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_2353_1 : blockOk 38 2353 1 = true := by decide +kernel
theorem rows_2354_1 : blockOk 38 2354 1 = true := by decide +kernel
theorem rows_2355_1 : blockOk 38 2355 1 = true := by decide +kernel
theorem rows_2356_1 : blockOk 38 2356 1 = true := by decide +kernel
theorem rows_2357_1 : blockOk 39 2357 1 = true := by decide +kernel
theorem rows_2358_1 : blockOk 39 2358 1 = true := by decide +kernel
theorem rows_2359_1 : blockOk 39 2359 1 = true := by decide +kernel
theorem rows_2360_1 : blockOk 39 2360 1 = true := by decide +kernel
theorem rows_2361_1 : blockOk 39 2361 1 = true := by decide +kernel
theorem rows_2362_1 : blockOk 39 2362 1 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
