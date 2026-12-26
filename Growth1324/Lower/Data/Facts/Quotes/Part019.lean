module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1791 to 1819

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1791_3 : blockOk 29 1791 3 = true := by decide +kernel
theorem rows_1794_2 : blockOk 29 1794 2 = true := by decide +kernel
theorem rows_1796_2 : blockOk 29 1796 2 = true := by decide +kernel
theorem rows_1798_2 : blockOk 30 1798 2 = true := by decide +kernel
theorem rows_1800_2 : blockOk 30 1800 2 = true := by decide +kernel
theorem rows_1802_2 : blockOk 30 1802 2 = true := by decide +kernel
theorem rows_1804_2 : blockOk 30 1804 2 = true := by decide +kernel
theorem rows_1806_2 : blockOk 30 1806 2 = true := by decide +kernel
theorem rows_1808_2 : blockOk 30 1808 2 = true := by decide +kernel
theorem rows_1810_2 : blockOk 30 1810 2 = true := by decide +kernel
theorem rows_1812_2 : blockOk 30 1812 2 = true := by decide +kernel
theorem rows_1814_2 : blockOk 30 1814 2 = true := by decide +kernel
theorem rows_1816_2 : blockOk 30 1816 2 = true := by decide +kernel
theorem rows_1818_2 : blockOk 30 1818 2 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
