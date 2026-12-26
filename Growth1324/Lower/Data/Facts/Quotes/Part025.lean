module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1945 to 1968

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1945_2 : blockOk 32 1945 2 = true := by decide +kernel
theorem rows_1947_2 : blockOk 32 1947 2 = true := by decide +kernel
theorem rows_1949_2 : blockOk 32 1949 2 = true := by decide +kernel
theorem rows_1951_2 : blockOk 32 1951 2 = true := by decide +kernel
theorem rows_1953_2 : blockOk 32 1953 2 = true := by decide +kernel
theorem rows_1955_2 : blockOk 32 1955 2 = true := by decide +kernel
theorem rows_1957_2 : blockOk 32 1957 2 = true := by decide +kernel
theorem rows_1959_2 : blockOk 32 1959 2 = true := by decide +kernel
theorem rows_1961_2 : blockOk 32 1961 2 = true := by decide +kernel
theorem rows_1963_2 : blockOk 32 1963 2 = true := by decide +kernel
theorem rows_1965_2 : blockOk 32 1965 2 = true := by decide +kernel
theorem rows_1967_2 : blockOk 32 1967 2 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
