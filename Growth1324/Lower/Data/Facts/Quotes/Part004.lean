module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 959 to 1060

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_959_7 : blockOk 16 959 7 = true := by decide +kernel
theorem rows_966_7 : blockOk 16 966 7 = true := by decide +kernel
theorem rows_973_7 : blockOk 16 973 7 = true := by decide +kernel
theorem rows_980_7 : blockOk 16 980 7 = true := by decide +kernel
theorem rows_987_6 : blockOk 17 987 6 = true := by decide +kernel
theorem rows_993_7 : blockOk 17 993 7 = true := by decide +kernel
theorem rows_1000_7 : blockOk 17 1000 7 = true := by decide +kernel
theorem rows_1007_7 : blockOk 17 1007 7 = true := by decide +kernel
theorem rows_1014_6 : blockOk 17 1014 6 = true := by decide +kernel
theorem rows_1020_7 : blockOk 17 1020 7 = true := by decide +kernel
theorem rows_1027_7 : blockOk 17 1027 7 = true := by decide +kernel
theorem rows_1034_7 : blockOk 17 1034 7 = true := by decide +kernel
theorem rows_1041_6 : blockOk 17 1041 6 = true := by decide +kernel
theorem rows_1047_7 : blockOk 18 1047 7 = true := by decide +kernel
theorem rows_1054_7 : blockOk 18 1054 7 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
