module

public import Growth1324.Lower.Finite.Prices.Chart.Store.OnePassPresence
public import Growth1324.Lower.Data.Prices.Pins
public import Growth1324.Lower.Data.Prices.Chart.Rows
public import Growth1324.Lower.Data.Prices.Chart.Columns
public import Growth1324.Lower.Data.Prices.Chart.FirstCells
public import Growth1324.Lower.Data.Prices.Chart.Cells.Table

/-! # The shared chart of 3,321 rows and 2,498 columns, all cells stored, columns in tree order

`shared` reads the emitted tables and nothing else. All 132,840 words of the cells, all addresses and all
first cells are stored, which is proved here before any cell is used.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.TreeChart
open Checker.Direct.Chart
open Growth1324.Lower

/-- The addresses. -/
noncomputable def table : Grid := frame 3321 2498 Data.Chart.Rows Data.Chart.Cols
/-- All cells, 40 words of 64 columns for each row. -/
noncomputable def own : Store := Bank.store Data.Chart.Zero Data.Chart.Cells.all 40 64
/-- The one grid that every range names. -/
noncomputable def shared : Grid := own.on table

/-! ## Presence, before any arithmetic -/

theorem rows_run : Data.Chart.Rows.run 0 = 3321 := by decide +kernel
theorem cols_run : Data.Chart.Cols.run 0 = 2498 := by decide +kernel
theorem zero_run : Data.Chart.Zero.run 0 = 3321 := by decide +kernel
theorem cells_run : Data.Chart.Cells.all.run 0 = 3321*40 := by decide +kernel

/-- Every row has its addresses, its first cell and all its words. -/
theorem row_stored {i : ℕ} (hi : i < 3321) : (∃ w, Data.Chart.Rows.find i = some w) ∧
    (∃ w, Data.Chart.Zero.find i = some w) ∧ Data.Chart.Cells.all.keeps 40 3321 i = true :=
  ⟨Bank.run_find rows_run (by decide) i (Nat.zero_le _) hi,
    Bank.run_find zero_run (by decide) i (Nat.zero_le _) hi,Bank.keeps_run cells_run hi⟩

/-- Every column has its addresses. -/
theorem col_stored {j : ℕ} (hj : j < 2498) : ∃ w, Data.Chart.Cols.find j = some w :=
  Bank.run_find cols_run (by decide) j (Nat.zero_le _) hj

/-- Every cell after the first of its row is read from a stored word. -/
theorem cell_stored {i j : ℕ} (hi : i < 3321) (hj : j < 2498) :
    ∃ w, Data.Chart.Cells.all.find (i*40+j/64) = some w :=
  Bank.keeps_word (Bank.keeps_run cells_run hi) (by decide) (by omega)

end Domino.Motif.TreeChart
