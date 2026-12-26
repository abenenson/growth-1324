module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1969 to 1990

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1969_2 : blockOk 32 1969 2 = true := by decide +kernel
theorem rows_1971_2 : blockOk 32 1971 2 = true := by decide +kernel
theorem rows_1973_2 : blockOk 32 1973 2 = true := by decide +kernel
theorem rows_1975_2 : blockOk 32 1975 2 = true := by decide +kernel
theorem rows_1977_2 : blockOk 32 1977 2 = true := by decide +kernel
theorem rows_1979_2 : blockOk 32 1979 2 = true := by decide +kernel
theorem rows_1981_2 : blockOk 32 1981 2 = true := by decide +kernel
theorem rows_1983_2 : blockOk 33 1983 2 = true := by decide +kernel
theorem rows_1985_2 : blockOk 33 1985 2 = true := by decide +kernel
theorem rows_1987_2 : blockOk 33 1987 2 = true := by decide +kernel
theorem rows_1989_2 : blockOk 33 1989 2 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
