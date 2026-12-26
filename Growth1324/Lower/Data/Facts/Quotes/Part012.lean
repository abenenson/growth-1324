module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1501 to 1548

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1501_4 : blockOk 25 1501 4 = true := by decide +kernel
theorem rows_1505_3 : blockOk 25 1505 3 = true := by decide +kernel
theorem rows_1508_4 : blockOk 25 1508 4 = true := by decide +kernel
theorem rows_1512_4 : blockOk 25 1512 4 = true := by decide +kernel
theorem rows_1516_4 : blockOk 25 1516 4 = true := by decide +kernel
theorem rows_1520_3 : blockOk 25 1520 3 = true := by decide +kernel
theorem rows_1523_4 : blockOk 25 1523 4 = true := by decide +kernel
theorem rows_1527_3 : blockOk 25 1527 3 = true := by decide +kernel
theorem rows_1530_3 : blockOk 25 1530 3 = true := by decide +kernel
theorem rows_1533_4 : blockOk 25 1533 4 = true := by decide +kernel
theorem rows_1537_3 : blockOk 25 1537 3 = true := by decide +kernel
theorem rows_1540_3 : blockOk 25 1540 3 = true := by decide +kernel
theorem rows_1543_3 : blockOk 25 1543 3 = true := by decide +kernel
theorem rows_1546_3 : blockOk 25 1546 3 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
