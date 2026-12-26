module

public import Growth1324.Lower.Finite.Prices.Quotes.Addresses.CellFreeTests

/-! # Addresses of the rows 0 to 1599

200 rows to a declaration, so that the memory of one theorem stays small.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.QuoteAddress
open Checker.Direct.Chart

theorem rows0 : bare.Rows 0 200 := Grid.rows_of (by decide +kernel)
theorem rows1 : bare.Rows 200 400 := Grid.rows_of (by decide +kernel)
theorem rows2 : bare.Rows 400 600 := Grid.rows_of (by decide +kernel)
theorem rows3 : bare.Rows 600 800 := Grid.rows_of (by decide +kernel)
theorem rows4 : bare.Rows 800 1000 := Grid.rows_of (by decide +kernel)
theorem rows5 : bare.Rows 1000 1200 := Grid.rows_of (by decide +kernel)
theorem rows6 : bare.Rows 1200 1400 := Grid.rows_of (by decide +kernel)
theorem rows7 : bare.Rows 1400 1600 := Grid.rows_of (by decide +kernel)

theorem rows_low : bare.Rows 0 1600 :=
  ((rows0.join rows1).join (rows2.join rows3)).join ((rows4.join rows5).join (rows6.join rows7))

end Domino.Motif.QuoteAddress
