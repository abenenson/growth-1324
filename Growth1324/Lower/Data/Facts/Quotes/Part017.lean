module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1716 to 1756

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1716_3 : blockOk 28 1716 3 = true := by decide +kernel
theorem rows_1719_3 : blockOk 28 1719 3 = true := by decide +kernel
theorem rows_1722_3 : blockOk 28 1722 3 = true := by decide +kernel
theorem rows_1725_3 : blockOk 28 1725 3 = true := by decide +kernel
theorem rows_1728_2 : blockOk 28 1728 2 = true := by decide +kernel
theorem rows_1730_3 : blockOk 28 1730 3 = true := by decide +kernel
theorem rows_1733_3 : blockOk 28 1733 3 = true := by decide +kernel
theorem rows_1736_3 : blockOk 28 1736 3 = true := by decide +kernel
theorem rows_1739_3 : blockOk 29 1739 3 = true := by decide +kernel
theorem rows_1742_3 : blockOk 29 1742 3 = true := by decide +kernel
theorem rows_1745_3 : blockOk 29 1745 3 = true := by decide +kernel
theorem rows_1748_3 : blockOk 29 1748 3 = true := by decide +kernel
theorem rows_1751_3 : blockOk 29 1751 3 = true := by decide +kernel
theorem rows_1754_3 : blockOk 29 1754 3 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
