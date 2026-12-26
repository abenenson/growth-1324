module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 855 to 958

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_855_9 : blockOk 14 855 9 = true := by decide +kernel
theorem rows_864_9 : blockOk 15 864 9 = true := by decide +kernel
theorem rows_873_7 : blockOk 15 873 7 = true := by decide +kernel
theorem rows_880_7 : blockOk 15 880 7 = true := by decide +kernel
theorem rows_887_7 : blockOk 15 887 7 = true := by decide +kernel
theorem rows_894_8 : blockOk 15 894 8 = true := by decide +kernel
theorem rows_902_8 : blockOk 15 902 8 = true := by decide +kernel
theorem rows_910_8 : blockOk 15 910 8 = true := by decide +kernel
theorem rows_918_8 : blockOk 15 918 8 = true := by decide +kernel
theorem rows_926_7 : blockOk 16 926 7 = true := by decide +kernel
theorem rows_933_6 : blockOk 16 933 6 = true := by decide +kernel
theorem rows_939_7 : blockOk 16 939 7 = true := by decide +kernel
theorem rows_946_7 : blockOk 16 946 7 = true := by decide +kernel
theorem rows_953_6 : blockOk 16 953 6 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
