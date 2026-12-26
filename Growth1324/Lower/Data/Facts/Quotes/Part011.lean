module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1452 to 1500

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1452_3 : blockOk 24 1452 3 = true := by decide +kernel
theorem rows_1455_4 : blockOk 24 1455 4 = true := by decide +kernel
theorem rows_1459_4 : blockOk 24 1459 4 = true := by decide +kernel
theorem rows_1463_4 : blockOk 24 1463 4 = true := by decide +kernel
theorem rows_1467_4 : blockOk 24 1467 4 = true := by decide +kernel
theorem rows_1471_4 : blockOk 24 1471 4 = true := by decide +kernel
theorem rows_1475_4 : blockOk 24 1475 4 = true := by decide +kernel
theorem rows_1479_4 : blockOk 24 1479 4 = true := by decide +kernel
theorem rows_1483_4 : blockOk 24 1483 4 = true := by decide +kernel
theorem rows_1487_4 : blockOk 25 1487 4 = true := by decide +kernel
theorem rows_1491_3 : blockOk 25 1491 3 = true := by decide +kernel
theorem rows_1494_3 : blockOk 25 1494 3 = true := by decide +kernel
theorem rows_1497_4 : blockOk 25 1497 4 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
