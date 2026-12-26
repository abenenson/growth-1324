module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 2311 to 2320

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_2311_1 : blockOk 38 2311 1 = true := by decide +kernel
theorem rows_2312_1 : blockOk 38 2312 1 = true := by decide +kernel
theorem rows_2313_1 : blockOk 38 2313 1 = true := by decide +kernel
theorem rows_2314_1 : blockOk 38 2314 1 = true := by decide +kernel
theorem rows_2315_1 : blockOk 38 2315 1 = true := by decide +kernel
theorem rows_2316_1 : blockOk 38 2316 1 = true := by decide +kernel
theorem rows_2317_1 : blockOk 38 2317 1 = true := by decide +kernel
theorem rows_2318_1 : blockOk 38 2318 1 = true := by decide +kernel
theorem rows_2319_1 : blockOk 38 2319 1 = true := by decide +kernel
theorem rows_2320_1 : blockOk 38 2320 1 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
