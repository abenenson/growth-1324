module

public import Growth1324.Lower.Finite.Prices.Chart.Store.LastHeaders
public import Growth1324.Lower.Finite.Prices.Quotes.Addresses.LowRows
public import Growth1324.Lower.Finite.Prices.Quotes.Addresses.HighRows
public import Growth1324.Lower.Finite.Prices.Quotes.Addresses.FirstColumns

/-! # All addresses of the shared chart

The ranges from `LowRows`, `HighRows` and `FirstColumns`, transferred to the shared chart and joined
with the last 128 rows and the last 128 columns. Nothing is evaluated here.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct.Chart

theorem rows_early : shared.Rows 0 3193 := own.rows_on (QuoteAddress.rows_low.join QuoteAddress.rows_high)
theorem cols_early : shared.Cols 0 2370 := own.cols_on QuoteAddress.cols_first

/-- **Every row of the shared chart has correct addresses.** -/
theorem rows_all : shared.Rows 0 3321 := rows_early.join rows_tail
/-- **Every column of the shared chart has correct addresses.** -/
theorem cols_all : shared.Cols 0 2498 := cols_early.join cols_late

end Domino.Motif.TreeChart
