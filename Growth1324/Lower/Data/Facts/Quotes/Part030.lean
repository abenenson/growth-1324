module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 2059 to 2081

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_2059_2 : blockOk 34 2059 2 = true := by decide +kernel
theorem rows_2061_2 : blockOk 34 2061 2 = true := by decide +kernel
theorem rows_2063_2 : blockOk 34 2063 2 = true := by decide +kernel
theorem rows_2065_2 : blockOk 34 2065 2 = true := by decide +kernel
theorem rows_2067_1 : blockOk 34 2067 1 = true := by decide +kernel
theorem rows_2068_2 : blockOk 34 2068 2 = true := by decide +kernel
theorem rows_2070_2 : blockOk 34 2070 2 = true := by decide +kernel
theorem rows_2072_2 : blockOk 34 2072 2 = true := by decide +kernel
theorem rows_2074_2 : blockOk 34 2074 2 = true := by decide +kernel
theorem rows_2076_2 : blockOk 34 2076 2 = true := by decide +kernel
theorem rows_2078_2 : blockOk 34 2078 2 = true := by decide +kernel
theorem rows_2080_2 : blockOk 34 2080 2 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
