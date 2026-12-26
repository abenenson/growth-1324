module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1295 to 1353

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1295_5 : blockOk 21 1295 5 = true := by decide +kernel
theorem rows_1300_5 : blockOk 22 1300 5 = true := by decide +kernel
theorem rows_1305_4 : blockOk 22 1305 4 = true := by decide +kernel
theorem rows_1309_4 : blockOk 22 1309 4 = true := by decide +kernel
theorem rows_1313_4 : blockOk 22 1313 4 = true := by decide +kernel
theorem rows_1317_5 : blockOk 22 1317 5 = true := by decide +kernel
theorem rows_1322_5 : blockOk 22 1322 5 = true := by decide +kernel
theorem rows_1327_3 : blockOk 22 1327 3 = true := by decide +kernel
theorem rows_1330_4 : blockOk 22 1330 4 = true := by decide +kernel
theorem rows_1334_4 : blockOk 22 1334 4 = true := by decide +kernel
theorem rows_1338_4 : blockOk 22 1338 4 = true := by decide +kernel
theorem rows_1342_4 : blockOk 22 1342 4 = true := by decide +kernel
theorem rows_1346_4 : blockOk 22 1346 4 = true := by decide +kernel
theorem rows_1350_4 : blockOk 22 1350 4 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
