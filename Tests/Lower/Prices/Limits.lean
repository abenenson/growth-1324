module

public import Tests.Lower.Prices.AcceptedPages

/-! # Score limits, the denominator, the old divisor, the bank and whole shards -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut.Limits
open Domino.Matched Domino.Tier Rows Accept
noncomputable section

/-! ## Score limits -/

/-- One tick below −32. `pageRow` accepts it, which is sound because the seat is raised. -/
theorem low_refused : verdict 1 1 plain (seatPage (o-320000000000000001))
    (honest 1 plain (seatPage (o-320000000000000001)) []) = ([.range],true) := by decide +kernel
/-- One tick above +32, listed. -/
theorem high_out : verdict 1 1 plain (seatPage (o+320000000000000001))
    (honest 1 plain (seatPage (o+320000000000000001)) [0]) = ([.range,.lanes],false) := by
  decide +kernel
/-- One tick above the largest stored score, in range and not listed. -/
theorem seat_refused : verdict 1 1 plain (seatPage (o+(2^59-320000000000000000)))
    (honest 1 plain (seatPage (o+(2^59-320000000000000000))) []) = ([.tied],true) := by
  decide +kernel

/-! ## The denominator -/

/-- Unit budgets and no credit at `den = 0`. Every other check passes. -/
theorem zero_refused : verdict 1 0 ⟨D,0,0,0,[]⟩ Refuse.zeroPage ⟨1,0,0,0,D,32*D,[]⟩ =
    ([.den],false) := by decide +kernel

/-- `ShardPaid` itself holds at `den = 0`, with and without pages. -/
def zeroShard (pages : List Page) : Shard := ⟨0,List.replicate 4 ⟨D,0,0,0,pages⟩⟩
theorem zero_paid : ShardPaid (zeroShard [Refuse.zeroPage]) 1 := old_sound (by decide +kernel)
theorem zero_pages {c : Column} (h : c ∈ (zeroShard []).cols) : c.pages = [] :=
  congrArg Column.pages (List.eq_of_mem_replicate h)
/-- A shard without pages reaches `ShardPaid` through the adapter as received, because its test
of the denominator belongs to a page. -/
theorem zero_vacuous : ShardPaid (zeroShard []) 0 :=
  rows_paid Bank.bank_ok Bank.short_ok (by decide +kernel) fun c hc p hp ↦ by
    rw [zero_pages hc] at hp
    exact absurd hp List.not_mem_nil

/-! ## The divisor `2^49` against the live rate check -/

/-- Unit budgets against a credit of 0.1251, with rate and credit divided by `2^49`. -/
def unitPage : Page := lone 0 D o
def oldRow : Cost.Cells :=
  ⟨1,rowRate D den/2^49,unitPage.credit den (col 100) 0/2^49,0,D,32*D,[]⟩
theorem old_false : ¬ Claim den (col 100) unitPage 0 := unpaid_line (by decide +kernel)
/-- The live check compares with `cut`, and it accepts this rate. `Refuse.legacy_refused`
compares with `2^49` instead. -/
theorem old_rate : Nat.ble (rowRate D den*D) (cut*(rowRate D den/2^49)) = true ∧
    Nat.ble (rowRate D den*D) (2^49*(rowRate D den/2^49)) = false := by decide +kernel
/-- The packed comparison accepts. The value tie fails, and the lane also fails the fallback. -/
theorem old_refused : verdict 1 den (col 100) unitPage oldRow = ([.tied,.lanes],false) ∧
    [Nat.ble (unitPage.debit 0+cut*(cellOf oldRow 0).credit)
        (unitPage.credit den (col 100) 0+cut*(cellOf oldRow 0).debit),
      Nat.ble (field unitPage.budget 64 0) (cellOf oldRow 0).budget,
      Nat.ble (Cut.seat (unitPage.score (col 100) 0)) (cellOf oldRow 0).score] =
        [false,true,true] := by decide +kernel
/-- With the divisor `cut` the ties pass and the packed comparison refuses. -/
theorem old_repaired : verdict 1 den (col 100) unitPage (honest den (col 100) unitPage []) =
    ([.bulk],false) := by decide +kernel

/-! ## The bank -/

/-- A short bank of zeros accepts a false lane. Its certificate fails in `Bank.zeros_refused`. -/
def cheapPage : Page := ⟨1,1,0,2^20,o,o,0⟩
theorem bank_needed : pageRow 0 0 1 plain cheapPage (honest 1 plain cheapPage []) = true ∧
    verdict 1 1 plain cheapPage (honest 1 plain cheapPage []) = ([.bulk],false) := by
  decide +kernel
theorem cheap_false : ¬ Claim 1 plain cheapPage 0 := unpaid_line (by decide +kernel)

/-! ## Shards -/

/-- Zero denominator, then five wrong lengths and no requirement at all. -/
theorem table_refused :
    [test [4,1] {table with den := 0} rows,test [5] table rows,test [4,2] table rows,
      test [4] table rows,test [4,1,1] table rows,test [1,4] table rows,test [] table rows] =
        List.replicate 7 false := by decide +kernel

/-- A missing page row, a missing column of rows, swapped rows and a missing column. -/
theorem rows_refused :
    [test [4,1] table (rows.map fun r ↦ r.take 1),test [4,1] table (rows.take 3),
      test [4,1] table (rows.map List.reverse),
      test [4,1] {table with cols := table.cols.take 3} (rows.take 3)] =
        List.replicate 4 false := by decide +kernel

/-- Four empty columns, then four pages that claim no lanes, both at `den = 1`. -/
def noPage : Page := ⟨0,0,0,0,0,0,0⟩
def noRow : Cost.Cells := honest 1 plain noPage []
theorem empty_refused :
    [test [] {zeroShard [] with den := 1} [[],[],[],[]],
      test [0] {zeroShard [noPage] with den := 1} [[noRow],[noRow],[noRow],[noRow]]] =
        [false,false] := by decide +kernel

end
end Domino.Shard.Cut.Limits
