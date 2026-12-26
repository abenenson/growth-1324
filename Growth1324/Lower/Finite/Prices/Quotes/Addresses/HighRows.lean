module

public import Growth1324.Lower.Finite.Prices.Quotes.Addresses.CellFreeTests

/-! # Addresses of the rows 1600 to 3192

200 rows to a declaration, so that the memory of one theorem stays small. The last range has 193.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.QuoteAddress
open Checker.Direct.Chart

theorem rows8 : bare.Rows 1600 1800 := Grid.rows_of (by decide +kernel)
theorem rows9 : bare.Rows 1800 2000 := Grid.rows_of (by decide +kernel)
theorem rows10 : bare.Rows 2000 2200 := Grid.rows_of (by decide +kernel)
theorem rows11 : bare.Rows 2200 2400 := Grid.rows_of (by decide +kernel)
theorem rows12 : bare.Rows 2400 2600 := Grid.rows_of (by decide +kernel)
theorem rows13 : bare.Rows 2600 2800 := Grid.rows_of (by decide +kernel)
theorem rows14 : bare.Rows 2800 3000 := Grid.rows_of (by decide +kernel)
theorem rows15 : bare.Rows 3000 3193 := Grid.rows_of (by decide +kernel)

theorem rows_high : bare.Rows 1600 3193 :=
  ((rows8.join rows9).join (rows10.join rows11)).join ((rows12.join rows13).join (rows14.join rows15))

end Domino.Motif.QuoteAddress
