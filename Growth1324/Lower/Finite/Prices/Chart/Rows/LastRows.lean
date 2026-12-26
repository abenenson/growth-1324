module

public import Growth1324.Lower.Finite.Prices.Chart.Rows.RegionOfRows
public import Growth1324.Lower.Finite.Prices.Chart.Rows.TreePlan

/-! # The rows 3313 to 3320 of the tree-order chart in all columns

Each row is closed in its own declaration, so the kernel keeps the words of one row at a time.
`late_goal` is the statement that enters `Region.rows` and `Grid.verify_of`.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct.Chart
open Checker.Direct.Chart.Whole
open Checker.Direct.Chart.Whole.Rowwise

theorem step_ok : Nat.beq own.step 64 = true := by decide +kernel
theorem wide_ok : Nat.blt 0 table.breadth = true := by decide +kernel
theorem size_ok : sizesOk table plan size = true := by decide +kernel

theorem row3313 : rowOk table MenuPage.config plan size own 3313 = true := by decide +kernel
theorem row3314 : rowOk table MenuPage.config plan size own 3314 = true := by decide +kernel
theorem row3315 : rowOk table MenuPage.config plan size own 3315 = true := by decide +kernel
theorem row3316 : rowOk table MenuPage.config plan size own 3316 = true := by decide +kernel
theorem row3317 : rowOk table MenuPage.config plan size own 3317 = true := by decide +kernel
theorem row3318 : rowOk table MenuPage.config plan size own 3318 = true := by decide +kernel
theorem row3319 : rowOk table MenuPage.config plan size own 3319 = true := by decide +kernel
theorem row3320 : rowOk table MenuPage.config plan size own 3320 = true := by decide +kernel

/-- The test of the whole range, assembled from its eight rows. -/
theorem rows_late : rowsOk table MenuPage.config plan size own 3313 3321 = true := by
  refine rows_from step_ok wide_ok size_ok fun i ai ib ↦ ?_
  have cases : i = 3313 ∨ i = 3314 ∨ i = 3315 ∨ i = 3316 ∨ i = 3317 ∨ i = 3318 ∨ i = 3319 ∨ i = 3320 := by
    omega
  rcases cases with e|e|e|e|e|e|e|e
  · exact e ▸ row3313
  · exact e ▸ row3314
  · exact e ▸ row3315
  · exact e ▸ row3316
  · exact e ▸ row3317
  · exact e ▸ row3318
  · exact e ▸ row3319
  · exact e ▸ row3320

/-- `region_of_rows` with the three tests written out, for variables. On the real chart this keeps the
elaborator from opening the tests. -/
theorem region_from {g : Grid} {h : Checker.Direct.Params} {q : Plan} {f : ℕ → ℕ} {s : Store} {a b : ℕ}
    (pos : 0 < a) (corner : (s.on g).corner h = true) (axis : g.axis 0 = 0) (plan : planOk g q = true)
    (zero : zeroOk g s = true) (rows : rowsOk g h q f s a b = true) : (s.on g).Region h a b 0 g.breadth :=
  region_of_rows f g h q s a b pos corner axis plan zero rows

theorem breadth_ok : table.breadth = 2498 := rfl

/-- The region of these rows on the shared grid. -/
theorem late_region : shared.Region MenuPage.config 3313 3321 0 2498 := by
  have x := region_from (Nat.succ_pos 3312) corner_test axis_ok plan_ok zero_ok rows_late
  rw [breadth_ok] at x
  exact x

/-- The form of the interface. -/
theorem late_goal : LateGoal := late_region

end Domino.Motif.TreeChart
