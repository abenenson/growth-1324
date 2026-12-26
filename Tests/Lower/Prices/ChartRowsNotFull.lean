module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RowRange
public import Tests.Lower.Prices.RefusedChartRows

/-! # Rows that are not full

A row is full when its last letter equals its length. The rows 3313 to 3320 are all full, so the other
branch of the test runs on stored numbers here. Row 1 is the shortest row that is
not full. The rows 186 to 191 have length 6 and the last letters 0 to 5. Row 3056 has length 11.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct.Chart
open Checker.Direct.Chart.Whole
open Checker.Direct.Chart.Whole.Rowwise
open MenuPage (config)

/-- The length and the last letter of these rows. -/
theorem open_labels : (List.map (fun i ↦ ((table.row i).key.length,letter table i))
    [1,186,187,188,189,190,191,3056]) = [(1,0),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(11,0)] := by
  decide +kernel

theorem open1 : rowsAt 1 1 = true := by decide +kernel
theorem open186 : rowsAt 186 2 = true := by decide +kernel
theorem open190 : rowsAt 190 2 = true := by decide +kernel
theorem open3056 : rowsAt 3056 1 = true := by decide +kernel

theorem open_region : shared.Region config 190 192 0 2498 := region_at (by decide) open190 rfl

/-- The lower end of the second cell of row 1, one unit more, is refused. -/
theorem open_low : rowsOk table config plan size (Refused.raised 1 0 (2^192)) 1 2 = false :=
  refuse_word (i := 1) (k := 0) (Refused.words_at ▸ by decide) (by decide) (by decide) (by decide +kernel)

/-- The width of the last cell of row 1, one unit more, is refused. -/
theorem open_high : rowsOk table config plan size (Refused.raised 1 39 (2^(192+128))) 1 2 = false :=
  refuse_word (i := 1) (k := 39) (Refused.words_at ▸ by decide) (by decide) (by decide) (by decide +kernel)

end Domino.Motif.TreeChart
