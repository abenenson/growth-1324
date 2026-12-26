module

public import Growth1324.Lower.Finite.Prices.Chart.Store.SharedChart
public import Growth1324.Lower.Data.Prices.Chart.RowIndex
public import Growth1324.Lower.Data.Prices.Chart.ColumnIndex

/-! # Hints of the tree-order chart

The two index tables supply row and column hints. Rows 3193 to 3320 and all 2,498 columns find themselves, so
every cell of rows 3193 to 3320 is read by its two codes (`late_read`).
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct.Chart
open Growth1324.Lower

noncomputable def rowHint : Checker.Direct.Code → ℕ := hint Data.Chart.RowIndex
noncomputable def colHint : Checker.Direct.Code → ℕ := hint Data.Chart.ColIndex

theorem row_hints : ∀ i, 3193 ≤ i → i < 3321 → rowHint (table.row i).key = i :=
  hints_of (key := fun i ↦ (table.row i).key) (by decide +kernel)
theorem col_hints : ∀ j, 0 ≤ j → j < 2498 → colHint (table.col j).key = j :=
  hints_of (key := fun j ↦ (table.col j).key) (by decide +kernel)

/-- The price ledger finds every cell of the late rows by its codes. -/
theorem late_read {i j : ℕ} (lo : 3193 ≤ i) (hi : i < 3321) (hj : j < 2498) :
    shared.cache rowHint colHint (shared.row i).key (shared.col j).key = some (shared.get i j) :=
  cache_hit hi hj (row_hints i lo hi) (col_hints j (Nat.zero_le _) hj)

end Domino.Motif.TreeChart
