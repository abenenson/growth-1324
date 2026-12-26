module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1549 to 1590

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1549_4 : blockOk 26 1549 4 = true := by decide +kernel
theorem rows_1553_2 : blockOk 26 1553 2 = true := by decide +kernel
theorem rows_1555_3 : blockOk 26 1555 3 = true := by decide +kernel
theorem rows_1558_3 : blockOk 26 1558 3 = true := by decide +kernel
theorem rows_1561_3 : blockOk 26 1561 3 = true := by decide +kernel
theorem rows_1564_3 : blockOk 26 1564 3 = true := by decide +kernel
theorem rows_1567_4 : blockOk 26 1567 4 = true := by decide +kernel
theorem rows_1571_3 : blockOk 26 1571 3 = true := by decide +kernel
theorem rows_1574_3 : blockOk 26 1574 3 = true := by decide +kernel
theorem rows_1577_3 : blockOk 26 1577 3 = true := by decide +kernel
theorem rows_1580_3 : blockOk 26 1580 3 = true := by decide +kernel
theorem rows_1583_2 : blockOk 26 1583 2 = true := by decide +kernel
theorem rows_1585_3 : blockOk 26 1585 3 = true := by decide +kernel
theorem rows_1588_3 : blockOk 26 1588 3 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
