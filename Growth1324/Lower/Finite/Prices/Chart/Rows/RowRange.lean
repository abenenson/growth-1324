module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.LastRows

/-! # A closed range of rows as a region of the shared chart

`rowsAt a n` is the test of the rows `a, …, a+n-1` in all columns. The kernel closes it in one
declaration, so the rows share the addresses of the columns. For `0 < a`, a passing test gives the region by `region_at`.
The ranges then join by `Region.rows`.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct.Chart
open Checker.Direct.Chart.Whole
open Checker.Direct.Chart.Whole.Rowwise

noncomputable def rowsAt (a n : Nat) : Bool := part (rowOk table MenuPage.config plan size own) a n

theorem region_at {a n b : ℕ} (pos : 0 < a) (ok : rowsAt a n = true) (sum : a+n = b) :
    shared.Region MenuPage.config a b 0 2498 := by
  subst sum
  have rows := rows_from step_ok wide_ok size_ok (part_iff.mp ok)
  have x := region_from pos corner_test axis_ok plan_ok zero_ok rows
  rw [breadth_ok] at x
  exact x

end Domino.Motif.TreeChart
