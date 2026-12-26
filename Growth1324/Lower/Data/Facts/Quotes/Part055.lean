module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 2391 to 2398

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_2391_1 : blockOk 39 2391 1 = true := by decide +kernel
theorem rows_2392_1 : blockOk 39 2392 1 = true := by decide +kernel
theorem rows_2393_1 : blockOk 39 2393 1 = true := by decide +kernel
theorem rows_2394_1 : blockOk 39 2394 1 = true := by decide +kernel
theorem rows_2395_1 : blockOk 39 2395 1 = true := by decide +kernel
theorem rows_2396_1 : blockOk 39 2396 1 = true := by decide +kernel
theorem rows_2397_1 : blockOk 39 2397 1 = true := by decide +kernel
theorem rows_2398_1 : blockOk 39 2398 1 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
