module

public import Growth1324.Lower.Finite.Prices.Quotes.AllQuotes
public import Growth1324.Lower.Finite.Prices.Chart.Rows.AllRows

/-! # The price rows are paid

`paid_rows` at the cells of the chart. No premise is left. The statement is `LowerTop.PaidRows`, written out. -/

@[expose] public section

set_option autoImplicit false

namespace Domino.Motif.TreeChart
open Checker.Direct.Chart
open Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Bind.Ticks.Real (ps)

/-- **All 2,400 price rows are paid.** -/
theorem paid_rows_closed :
    RowsPaid ps (1000000/11000001) (11000001/1000000-joint (1000000/11000001) [] []) 0 2400 :=
  paid_rows chart_region

end Domino.Motif.TreeChart
