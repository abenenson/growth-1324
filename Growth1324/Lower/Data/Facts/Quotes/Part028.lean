module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 2014 to 2036

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_2014_2 : blockOk 33 2014 2 = true := by decide +kernel
theorem rows_2016_2 : blockOk 33 2016 2 = true := by decide +kernel
theorem rows_2018_2 : blockOk 33 2018 2 = true := by decide +kernel
theorem rows_2020_2 : blockOk 33 2020 2 = true := by decide +kernel
theorem rows_2022_2 : blockOk 33 2022 2 = true := by decide +kernel
theorem rows_2024_2 : blockOk 33 2024 2 = true := by decide +kernel
theorem rows_2026_2 : blockOk 33 2026 2 = true := by decide +kernel
theorem rows_2028_2 : blockOk 33 2028 2 = true := by decide +kernel
theorem rows_2030_2 : blockOk 33 2030 2 = true := by decide +kernel
theorem rows_2032_1 : blockOk 33 2032 1 = true := by decide +kernel
theorem rows_2033_2 : blockOk 33 2033 2 = true := by decide +kernel
theorem rows_2035_2 : blockOk 33 2035 2 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
