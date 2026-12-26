module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1405 to 1451

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1405_4 : blockOk 23 1405 4 = true := by decide +kernel
theorem rows_1409_4 : blockOk 23 1409 4 = true := by decide +kernel
theorem rows_1413_3 : blockOk 23 1413 3 = true := by decide +kernel
theorem rows_1416_4 : blockOk 23 1416 4 = true := by decide +kernel
theorem rows_1420_3 : blockOk 23 1420 3 = true := by decide +kernel
theorem rows_1423_4 : blockOk 24 1423 4 = true := by decide +kernel
theorem rows_1427_4 : blockOk 24 1427 4 = true := by decide +kernel
theorem rows_1431_4 : blockOk 24 1431 4 = true := by decide +kernel
theorem rows_1435_4 : blockOk 24 1435 4 = true := by decide +kernel
theorem rows_1439_3 : blockOk 24 1439 3 = true := by decide +kernel
theorem rows_1442_3 : blockOk 24 1442 3 = true := by decide +kernel
theorem rows_1445_4 : blockOk 24 1445 4 = true := by decide +kernel
theorem rows_1449_3 : blockOk 24 1449 3 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
