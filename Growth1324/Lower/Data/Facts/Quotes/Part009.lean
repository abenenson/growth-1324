module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1354 to 1404

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1354_5 : blockOk 22 1354 5 = true := by decide +kernel
theorem rows_1359_4 : blockOk 22 1359 4 = true := by decide +kernel
theorem rows_1363_3 : blockOk 23 1363 3 = true := by decide +kernel
theorem rows_1366_3 : blockOk 23 1366 3 = true := by decide +kernel
theorem rows_1369_4 : blockOk 23 1369 4 = true := by decide +kernel
theorem rows_1373_4 : blockOk 23 1373 4 = true := by decide +kernel
theorem rows_1377_4 : blockOk 23 1377 4 = true := by decide +kernel
theorem rows_1381_4 : blockOk 23 1381 4 = true := by decide +kernel
theorem rows_1385_4 : blockOk 23 1385 4 = true := by decide +kernel
theorem rows_1389_4 : blockOk 23 1389 4 = true := by decide +kernel
theorem rows_1393_4 : blockOk 23 1393 4 = true := by decide +kernel
theorem rows_1397_4 : blockOk 23 1397 4 = true := by decide +kernel
theorem rows_1401_4 : blockOk 23 1401 4 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
