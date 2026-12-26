module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 2037 to 2058

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_2037_2 : blockOk 33 2037 2 = true := by decide +kernel
theorem rows_2039_2 : blockOk 33 2039 2 = true := by decide +kernel
theorem rows_2041_2 : blockOk 33 2041 2 = true := by decide +kernel
theorem rows_2043_2 : blockOk 33 2043 2 = true := by decide +kernel
theorem rows_2045_2 : blockOk 33 2045 2 = true := by decide +kernel
theorem rows_2047_2 : blockOk 34 2047 2 = true := by decide +kernel
theorem rows_2049_2 : blockOk 34 2049 2 = true := by decide +kernel
theorem rows_2051_2 : blockOk 34 2051 2 = true := by decide +kernel
theorem rows_2053_2 : blockOk 34 2053 2 = true := by decide +kernel
theorem rows_2055_2 : blockOk 34 2055 2 = true := by decide +kernel
theorem rows_2057_2 : blockOk 34 2057 2 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
