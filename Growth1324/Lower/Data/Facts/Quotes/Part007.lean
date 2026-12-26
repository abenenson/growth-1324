module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1221 to 1294

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1221_5 : blockOk 20 1221 5 = true := by decide +kernel
theorem rows_1226_5 : blockOk 20 1226 5 = true := by decide +kernel
theorem rows_1231_5 : blockOk 20 1231 5 = true := by decide +kernel
theorem rows_1236_5 : blockOk 20 1236 5 = true := by decide +kernel
theorem rows_1241_5 : blockOk 21 1241 5 = true := by decide +kernel
theorem rows_1246_4 : blockOk 21 1246 4 = true := by decide +kernel
theorem rows_1250_5 : blockOk 21 1250 5 = true := by decide +kernel
theorem rows_1255_5 : blockOk 21 1255 5 = true := by decide +kernel
theorem rows_1260_5 : blockOk 21 1260 5 = true := by decide +kernel
theorem rows_1265_5 : blockOk 21 1265 5 = true := by decide +kernel
theorem rows_1270_5 : blockOk 21 1270 5 = true := by decide +kernel
theorem rows_1275_5 : blockOk 21 1275 5 = true := by decide +kernel
theorem rows_1280_5 : blockOk 21 1280 5 = true := by decide +kernel
theorem rows_1285_5 : blockOk 21 1285 5 = true := by decide +kernel
theorem rows_1290_5 : blockOk 21 1290 5 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
