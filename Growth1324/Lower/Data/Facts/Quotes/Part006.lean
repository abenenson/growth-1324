module

public import Growth1324.Lower.Finite.Prices.Quotes.BlockTest

/-! # Prices of the rows 1143 to 1220

`rows_a_k` is the kernel test of the rows `a, …, a+k-1`. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart.QuoteRows

theorem rows_1143_6 : blockOk 19 1143 6 = true := by decide +kernel
theorem rows_1149_5 : blockOk 19 1149 5 = true := by decide +kernel
theorem rows_1154_5 : blockOk 19 1154 5 = true := by decide +kernel
theorem rows_1159_5 : blockOk 19 1159 5 = true := by decide +kernel
theorem rows_1164_5 : blockOk 19 1164 5 = true := by decide +kernel
theorem rows_1169_6 : blockOk 19 1169 6 = true := by decide +kernel
theorem rows_1175_5 : blockOk 20 1175 5 = true := by decide +kernel
theorem rows_1180_6 : blockOk 20 1180 6 = true := by decide +kernel
theorem rows_1186_5 : blockOk 20 1186 5 = true := by decide +kernel
theorem rows_1191_5 : blockOk 20 1191 5 = true := by decide +kernel
theorem rows_1196_6 : blockOk 20 1196 6 = true := by decide +kernel
theorem rows_1202_4 : blockOk 20 1202 4 = true := by decide +kernel
theorem rows_1206_5 : blockOk 20 1206 5 = true := by decide +kernel
theorem rows_1211_5 : blockOk 20 1211 5 = true := by decide +kernel
theorem rows_1216_5 : blockOk 20 1216 5 = true := by decide +kernel

end Domino.Motif.TreeChart.QuoteRows
