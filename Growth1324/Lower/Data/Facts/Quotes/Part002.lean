module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 708 to 854

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_708_11 : blockOk 12 708 11 = true := by decide +kernel
theorem rows_719_11 : blockOk 12 719 11 = true := by decide +kernel
theorem rows_730_10 : blockOk 12 730 10 = true := by decide +kernel
theorem rows_740_11 : blockOk 13 740 11 = true := by decide +kernel
theorem rows_751_11 : blockOk 13 751 11 = true := by decide +kernel
theorem rows_762_10 : blockOk 13 762 10 = true := by decide +kernel
theorem rows_772_10 : blockOk 13 772 10 = true := by decide +kernel
theorem rows_782_10 : blockOk 13 782 10 = true := by decide +kernel
theorem rows_792_10 : blockOk 13 792 10 = true := by decide +kernel
theorem rows_802_9 : blockOk 14 802 9 = true := by decide +kernel
theorem rows_811_9 : blockOk 14 811 9 = true := by decide +kernel
theorem rows_820_9 : blockOk 14 820 9 = true := by decide +kernel
theorem rows_829_9 : blockOk 14 829 9 = true := by decide +kernel
theorem rows_838_8 : blockOk 14 838 8 = true := by decide +kernel
theorem rows_846_9 : blockOk 14 846 9 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
