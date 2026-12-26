module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1921 to 1944

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1921_2 : blockOk 32 1921 2 = true := by decide +kernel
theorem rows_1923_2 : blockOk 32 1923 2 = true := by decide +kernel
theorem rows_1925_2 : blockOk 32 1925 2 = true := by decide +kernel
theorem rows_1927_2 : blockOk 32 1927 2 = true := by decide +kernel
theorem rows_1929_2 : blockOk 32 1929 2 = true := by decide +kernel
theorem rows_1931_2 : blockOk 32 1931 2 = true := by decide +kernel
theorem rows_1933_2 : blockOk 32 1933 2 = true := by decide +kernel
theorem rows_1935_2 : blockOk 32 1935 2 = true := by decide +kernel
theorem rows_1937_2 : blockOk 32 1937 2 = true := by decide +kernel
theorem rows_1939_2 : blockOk 32 1939 2 = true := by decide +kernel
theorem rows_1941_2 : blockOk 32 1941 2 = true := by decide +kernel
theorem rows_1943_2 : blockOk 32 1943 2 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
