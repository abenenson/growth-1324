module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1061 to 1142

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1061_6 : blockOk 18 1061 6 = true := by decide +kernel
theorem rows_1067_6 : blockOk 18 1067 6 = true := by decide +kernel
theorem rows_1073_7 : blockOk 18 1073 7 = true := by decide +kernel
theorem rows_1080_6 : blockOk 18 1080 6 = true := by decide +kernel
theorem rows_1086_5 : blockOk 18 1086 5 = true := by decide +kernel
theorem rows_1091_6 : blockOk 18 1091 6 = true := by decide +kernel
theorem rows_1097_6 : blockOk 18 1097 6 = true := by decide +kernel
theorem rows_1103_6 : blockOk 18 1103 6 = true := by decide +kernel
theorem rows_1109_6 : blockOk 19 1109 6 = true := by decide +kernel
theorem rows_1115_5 : blockOk 19 1115 5 = true := by decide +kernel
theorem rows_1120_5 : blockOk 19 1120 5 = true := by decide +kernel
theorem rows_1125_6 : blockOk 19 1125 6 = true := by decide +kernel
theorem rows_1131_6 : blockOk 19 1131 6 = true := by decide +kernel
theorem rows_1137_6 : blockOk 19 1137 6 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
