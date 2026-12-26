module

public import Growth1324.Lower.Finite.Prices.Chart.Store.OnePassPresence
public import Growth1324.Lower.Data.Prices.Chart.Rows
public import Growth1324.Lower.Data.Prices.Chart.Columns

/-! # Addresses of the shared chart without its cells

The tests of the addresses never read a cell. `bare` is the frame of the 3,321 rows and 2,498 columns with nothing
in its cells, so the ranges are tested without the tables of cells. `Store.rows_on` and `Store.cols_on` move a range
to the same frame with any store.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Checker.Direct.Chart.Store

/-- A store changes the cells only, so the address tests of the rows stay. -/
theorem rows_on (s : Store) {g : Grid} {a b : ℕ} (h : g.Rows a b) : (s.on g).Rows a b := h
/-- The same for the columns. -/
theorem cols_on (s : Store) {g : Grid} {c d : ℕ} (h : g.Cols c d) : (s.on g).Cols c d := h

end Domino.Checker.Direct.Chart.Store

namespace Domino.Motif.QuoteAddress
open Checker.Direct.Chart
open Growth1324.Lower

/-- The addresses alone. -/
noncomputable def bare : Grid := frame 3321 2498 Data.Chart.Rows Data.Chart.Cols

/-! ## Presence, before any address is read -/

theorem rows_run : Data.Chart.Rows.run 0 = 3321 := by decide +kernel
theorem cols_run : Data.Chart.Cols.run 0 = 2498 := by decide +kernel

theorem row_stored {i : ℕ} (hi : i < 3321) : ∃ w, Data.Chart.Rows.find i = some w :=
  Bank.run_find rows_run (by decide) i (Nat.zero_le _) hi
theorem col_stored {j : ℕ} (hj : j < 2498) : ∃ w, Data.Chart.Cols.find j = some w :=
  Bank.run_find cols_run (by decide) j (Nat.zero_le _) hj

end Domino.Motif.QuoteAddress
