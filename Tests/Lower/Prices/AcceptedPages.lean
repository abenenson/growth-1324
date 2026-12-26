module

public import Tests.Lower.Pages.StoredRows

/-! # Accepted pages, and a shard that reaches `ShardPaid`

Every row here passes all twelve checks on the certified bank. Each edge is the last accepted
value. See `Tests.Lower.Prices.WidthTest` for the refused rate and `Tests.Lower.Prices.Limits` for refused scores.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut.Accept
open Domino.Matched Domino.Tier Rows
noncomputable section

/-- An empty list of failed checks pays every required lane, by the two bank checks. -/
theorem verdict_paid {need d : ℕ} {c : Column} {p : Page} {x : Cost.Cells} {ok : Bool}
    (h : verdict need d c p x = ([],ok)) {i : ℕ} (hi : i < need) : Claim d c p i :=
  guardRow_paid (Wide.above Bank.bank_ok) Bank.short_ok
    (faults_nil.mp (congrArg Prod.fst h)) hi

/-! ## Pages -/

theorem good_ok : verdict 4 den (col 35) good (goodRow 35) = ([],true) := by decide +kernel

theorem good_paid {i : ℕ} (hi : i < 4) : Claim den (col 35) good i := verdict_paid good_ok hi

/-- Exact equality `0.35 * 0.35 = 0.1225` needs the list. -/
def equalPage : Page := ⟨1,1225*10^12*Axes.S*den,0,35*10^14,o,o,0⟩
theorem equal_ok : verdict 1 den (col 35) equalPage (honest den (col 35) equalPage [0]) =
    ([],true) := by decide +kernel

/-- The largest accepted rate. The row overstates its rate, which the rate check allows. -/
def edgePage : Page := ⟨1,2^190,0,0,o,o,0⟩
def edgeRow (rate : ℕ) : Cost.Cells := {honest 1 plain edgePage [] with rate := rate}
theorem width_ok : verdict 1 1 plain edgePage (edgeRow (2^239-1)) = ([],true) := by decide +kernel

/-- Scores −32 and +32, and the largest score that fits its 59 bits. -/
theorem low_ok : verdict 1 1 plain (seatPage (o-320000000000000000))
    (honest 1 plain (seatPage (o-320000000000000000)) []) = ([],true) := by decide +kernel
theorem high_ok : verdict 1 1 plain (seatPage (o+320000000000000000))
    (honest 1 plain (seatPage (o+320000000000000000)) [0]) = ([],true) := by decide +kernel
theorem seat_ok : verdict 1 1 plain (seatPage (o+(2^59-1-320000000000000000)))
    (honest 1 plain (seatPage (o+(2^59-1-320000000000000000))) []) = ([],true) := by
  decide +kernel

/-- A credit of `2^432` runs into lane 1 of the stored word, and lane 1 really has it. -/
def spillCol : Column := ⟨1,1,0,2^343*cut,[]⟩
def spillRow : Cost.Cells := ⟨2,2^72,2^432,0,2^54,put 59 [32*D,32*D],[0]⟩
def spillPage (plus : ℕ) : Page := ⟨2,put 192 [0,plus],0,put 64 [0,1],put 64 [o,o],put 64 [o,o],1⟩
theorem spill_word : (spillPage 0).credit 1 spillCol 0 = cut*2^432 := by decide +kernel
theorem spill_ok : verdict 2 1 spillCol (spillPage (2^45)) spillRow = ([],true) := by
  decide +kernel

/-! ## A shard -/

def small : Page := lone 0 (35*10^14) o

/-- Four fixed budgets, two pages each, five lanes in a column. -/
def table : Shard := ⟨den,[35,34,33,32].map fun k ↦ {col k with pages := [good,small]}⟩

def rows : List (List Cost.Cells) :=
  [35,34,33,32].map fun k ↦ [goodRow k,honest den (col k) small []]

def test (lens : List ℕ) (s : Shard) (r : List (List Cost.Cells)) : Bool :=
  guardShard lens Bank.shortC Bank.shortF s r

theorem table_ok : test [4,1] table rows = true := by decide +kernel

/-- `ShardPaid` on literal pages and literal rows, with every premise discharged. -/
theorem table_paid : 0 < table.den ∧ 0 < [4,1].sum ∧
    (∀ c ∈ table.cols, c.pages.map Page.n = [4,1]) ∧ ShardPaid table 5 :=
  guardShard_paid Bank.bank_ok Bank.short_ok table_ok

theorem test_rows {lens : List ℕ} {s : Shard} {r : List (List Cost.Cells)}
    (ok : test lens s r = true) : ∀ c ∈ s.cols, ∀ p ∈ c.pages,
      ∃ d, pageRow Bank.shortC Bank.shortF s.den c p d = true := by
  simp only [test,guardShard,Bool.and_eq_true] at ok
  intro c hc p hp
  obtain ⟨d,h⟩ := (colsOk_rows ok.2.2.2 c hc).2 p hp
  exact ⟨d,(guardRow_elim h).2.2.2.2⟩

/-- The adapter as received gives the same payment proof on this shard. -/
theorem table_paid_bulk : ShardPaid table 5 :=
  rows_paid Bank.bank_ok Bank.short_ok (by decide +kernel) (test_rows table_ok)

end
end Domino.Shard.Cut.Accept
