module

public import Growth1324.Lower.Finite.Prices.Quotes.Addresses.CellFreeTests

/-! # Addresses of the columns 0 to 2369

200 columns to a declaration, so that the memory of one theorem stays small. The last range has 170.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.QuoteAddress
open Checker.Direct.Chart

theorem cols0 : bare.Cols 0 200 := Grid.cols_of (by decide +kernel)
theorem cols1 : bare.Cols 200 400 := Grid.cols_of (by decide +kernel)
theorem cols2 : bare.Cols 400 600 := Grid.cols_of (by decide +kernel)
theorem cols3 : bare.Cols 600 800 := Grid.cols_of (by decide +kernel)
theorem cols4 : bare.Cols 800 1000 := Grid.cols_of (by decide +kernel)
theorem cols5 : bare.Cols 1000 1200 := Grid.cols_of (by decide +kernel)
theorem cols6 : bare.Cols 1200 1400 := Grid.cols_of (by decide +kernel)
theorem cols7 : bare.Cols 1400 1600 := Grid.cols_of (by decide +kernel)
theorem cols8 : bare.Cols 1600 1800 := Grid.cols_of (by decide +kernel)
theorem cols9 : bare.Cols 1800 2000 := Grid.cols_of (by decide +kernel)
theorem cols10 : bare.Cols 2000 2200 := Grid.cols_of (by decide +kernel)
theorem cols11 : bare.Cols 2200 2370 := Grid.cols_of (by decide +kernel)

theorem cols_first : bare.Cols 0 2370 :=
  (((cols0.join cols1).join (cols2.join cols3)).join ((cols4.join cols5).join (cols6.join cols7))).join
    ((cols8.join cols9).join (cols10.join cols11))

end Domino.Motif.QuoteAddress
