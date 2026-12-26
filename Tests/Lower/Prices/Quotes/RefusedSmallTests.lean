module

public import Growth1324.Lower.Finite.Prices.Quotes.Pages.SourceMarks
public import Growth1324.Lower.Finite.Prices.Quotes.Addresses.RowHints

/-! # Refusals of the small tests

Each test accepts the real place and refuses it after one change. `empty_column` shows the one test that needs the
presence of its records beside it.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.QuoteSmallControls
open Checker.Direct.Chart
open Growth1324.Lower
open Growth1324.Lower.Data.Shards (Partners)
open Bind.Ticks.Real (marksWord)
open QuoteMarks (agree keyed)
open TreeChart (table axisTest)

/-- The bank with `f` applied to the number under the key `i`. -/
noncomputable def put (t : Bank) (i : Nat) (f : Nat → Nat) : Bank :=
  Bank.rec (motive := fun _ ↦ Bank) (fun k w ↦ .slot k (bif Nat.beq k i then f w else w))
    (fun p _ _ l r ↦ .fork p l r) t

/-- One unit more in the field that starts at bit `at_`. -/
def raise (at_ w : Nat) : Nat := Nat.add w (Nat.pow 2 at_)

/-! ## Marks -/

/-- The seed: the budget, the first and the second coordinate one unit off in the partner table. -/
theorem partner_refused : [agree marksWord Partners 0,agree marksWord (put Partners 0 (raise 0)) 0,
    agree marksWord (put Partners 0 (raise 4096)) 0,agree marksWord (put Partners 0 (raise 8192)) 0] =
    [true,false,false,false] := by decide +kernel

/-- The same changes in the word of the sources. The neighbour still agrees. -/
theorem source_refused : [agree (raise 96 marksWord) Partners 0,agree (raise 160 marksWord) Partners 0,
    agree (raise 208 marksWord) Partners 0,agree (raise 96 marksWord) Partners 1] = [false,false,false,true] := by
  decide +kernel

/-- Source 2399 at slot 31 of record 37, with a unit error, a zero record or a copy of record 36. -/
theorem last_refused : [agree marksWord Partners 2399,agree marksWord (put Partners 37 (raise 1984)) 2399,
    agree marksWord (put Partners 37 fun _ ↦ 0) 2399,
    agree marksWord (put Partners 37 fun _ ↦ Partners.get 36) 2399] = [true,false,false,false] := by decide +kernel

/-- Compare the seed budget with partner 1 and extend the key check through place 2400. -/
theorem order_refused : [Nat.beq (PageCells.slice marksWord 96 64) (PageCells.slice (Partners.get 0) 64 64),
    keyed marksWord 0 2400,keyed marksWord 0 2401] = [false,true,false] := by decide +kernel

/-! ## Addresses -/

/-- The frame with one changed row, and with one changed column. -/
noncomputable def rowed (i : Nat) (f : Nat → Nat) : Checker.Direct.Chart.Grid :=
  frame 3321 2498 (put Data.Chart.Rows i f) Data.Chart.Cols
noncomputable def coled (j : Nat) (f : Nat → Nat) : Checker.Direct.Chart.Grid :=
  frame 3321 2498 Data.Chart.Rows (put Data.Chart.Cols j f)

/-- Row 1000: the first address of each list one off, and no record. The row before still passes. -/
theorem row_refused : [table.rowTest 1000,(rowed 1000 (raise 95)).rowTest 1000,(rowed 1000 (raise 323)).rowTest 1000,
    (rowed 1000 fun _ ↦ 0).rowTest 1000,(rowed 1000 (raise 95)).rowTest 999] = [true,false,false,false,true] := by
  decide +kernel

/-- Column 1000: the first address of each list one off, and its row one off. -/
theorem col_refused : [table.colOk 1000,(coled 1000 (raise 95)).colOk 1000,(coled 1000 (raise 323)).colOk 1000,
    (coled 1000 (raise 551)).colOk 1000] = [true,false,false,false] := by decide +kernel

/-- **A column without a record passes the address test**, because it reads as the empty code with row 0. The same
holds for the first column past the end. So `Cols` alone does not show that a column is stored: that is `col_stored`,
and the hints of the columns refuse the empty record too. A row past the end is refused by its own test. -/
theorem empty_column : [(coled 1000 fun _ ↦ 0).colOk 1000,table.colOk 2498,
    hintsOk TreeChart.colHint (fun j ↦ (table.col j).key) 999 1001,
    hintsOk TreeChart.colHint (fun j ↦ ((coled 1000 fun _ ↦ 0).col j).key) 999 1001,table.rowTest 3321] =
    [true,true,true,false,false] := by decide +kernel

/-! ## Hints -/

/-- The index table of the rows with a change under the code of column `j`. -/
noncomputable def hinted (j : Nat) (f : Nat → Nat) : Checker.Direct.Code → Nat :=
  hint (atNat (word (table.col j).key) fun k ↦ put Data.Chart.RowIndex k f)

/-- Column 1000: the next row as its hint, and no hint. The next column still passes. -/
theorem hint_refused : [axisTest TreeChart.rowHint table 1000,axisTest (hinted 1000 Nat.succ) table 1000,
    axisTest (hinted 1000 fun _ ↦ 0) table 1000,axisTest (hinted 1000 Nat.succ) table 1001] =
    [true,false,false,true] := by decide +kernel

end Domino.Motif.QuoteSmallControls
