module

public import Growth1324.Lower.Finite.Prices.Chart.Store.SharedChart

/-! # The header of the tree-order chart, first ranges

The corner, and the address tests of the last 128 rows and the last 128 columns.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct.Chart

theorem corner_ok : shared.corner MenuPage.config = true := by decide +kernel
theorem rows_tail : shared.Rows 3193 3321 := Grid.rows_of (by decide +kernel)
theorem cols_late : shared.Cols 2370 2498 := Grid.cols_of (by decide +kernel)

end Domino.Motif.TreeChart
