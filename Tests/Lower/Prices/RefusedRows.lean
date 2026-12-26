module

public import Tests.Lower.Prices.AcceptedPages

/-! # Refused rows, one fault at a time

Each control changes one thing in an accepted row, or states a false claim. The list names every check that
fails, and the second entry is the answer of `pageRow` as received. Where the claim is false, `¬ Claim` is
proved over the reals. `Tests.Lower.Prices.WidthTest` and `Tests.Lower.Prices.Limits` hold the rest.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut.Reject
open Domino.Matched Domino.Tier Rows Accept
noncomputable section

/-! ## Overflow into the next lane, and bits outside the lanes -/

/-- Lane 1 claims `1 ≤ 0`. Its stored credit came from lane 0, and both page equalities hold. -/
theorem spill_refused : verdict 2 1 spillCol (spillPage 0) spillRow = ([.tied,.lanes],false) := by
  decide +kernel
theorem spill_false : ¬ Claim 1 spillCol (spillPage 0) 1 :=
  unpaid_rate (by decide +kernel) (by decide +kernel)

/-- A bit above the 343 bits of a credit lane. -/
def barePage (n : ℕ) : Page := ⟨n,0,0,1,put 64 [o,o],put 64 [o,o],0⟩
theorem credit_padded : verdict 1 1 plain (barePage 1) ⟨1,2^72,2^343,0,1,32*D,[]⟩ =
    ([.credit],false) := by decide +kernel
/-- A bit above the 342 bits of a debit lane borrows for its own lane. -/
theorem debit_padded : verdict 2 1 plain (barePage 2) ⟨2,2^72,0,2^343,1,put 59 [32*D,32*D],[1]⟩ =
    ([.debit],false) := by decide +kernel
theorem bare_false : ¬ Claim 1 plain (barePage 1) 0 ∧ ¬ Claim 1 plain (barePage 2) 0 :=
  ⟨unpaid_rate (by decide +kernel) (by decide +kernel),
    unpaid_rate (by decide +kernel) (by decide +kernel)⟩

/-! ## Length -/

/-- Budgets 0.36: the claim is `0.1296 ≤ 0.1251`. -/
def high : Page := lone 0 (36*10^14) o
def highRow : Cost.Cells := honest den (col 36) high []
theorem high_false : ¬ Claim den (col 36) high 0 := unpaid_line (by decide +kernel)
theorem high_refused : verdict 1 den (col 36) high highRow = ([.bulk],false) := by decide +kernel

/-- A row that stores no lanes would skip the price. -/
theorem short_row : verdict 1 den (col 36) high {highRow with n := 0,credit := 0} =
    ([.len],false) := by decide +kernel

/-- A page that claims no lanes is accepted by `pageRow`. The requirement refuses it, and a
requirement of zero is refused as well. -/
def noPage : Page := ⟨0,0,0,0,0,0,0⟩
def noRow : Cost.Cells := honest den (col 36) noPage []
theorem empty_refused : verdict 1 den (col 36) noPage noRow = ([.size],true) ∧
    verdict 0 den (col 36) noPage noRow = ([.need],true) := by decide +kernel

/-- The accepted page of four lanes, when three or five are required. -/
theorem size_refused : verdict 3 den (col 35) good (goodRow 35) = ([.size],true) ∧
    verdict 5 den (col 35) good (goodRow 35) = ([.size],true) := by decide +kernel

/-! ## The list -/

/-- A false lane is not excused by the list. -/
theorem listed_refused : verdict 1 den (col 36) high {highRow with miss := [0]} =
    ([.lanes],false) := by decide +kernel
/-- The equality case left out of the list. The claim is true. -/
theorem equal_omitted : verdict 1 den (col 35) equalPage (honest den (col 35) equalPage []) =
    ([.bulk],false) := by decide +kernel
/-- Lane 3 of the accepted page left out of the list. `pageRow` takes it on the present test. -/
theorem good_omitted : verdict 4 den (col 35) good {goodRow 35 with miss := []} =
    ([.tied],true) := by decide +kernel
/-- The smallest case: budget `2^54` stored as zero, not listed, and a true claim. -/
def backPage : Page := ⟨1,2^42,0,2^54,o,o,0⟩
def backRow (miss : List ℕ) : Cost.Cells := ⟨1,2^72,2^64,0,0,32*D,miss⟩
theorem fallback_open : verdict 1 1 plain backPage (backRow []) = ([.tied],true) ∧
    verdict 1 1 plain backPage (backRow [0]) = ([],true) := by decide +kernel

/-! ## One stored field, with a false claim that the packed comparison accepts -/

theorem rate_low : verdict 1 den (col 36) high {highRow with rate := storedRate (34*10^14) den} =
    ([.rate],false) := by decide +kernel
theorem credit_high : verdict 1 den (col 36) high {highRow with credit := 2*highRow.credit} =
    ([.tied,.lanes],false) := by decide +kernel
theorem budget_low : verdict 1 den (col 36) high {highRow with budget := 34*10^14} =
    ([.tied,.lanes],false) := by decide +kernel

/-- `0.1225 + 0.0027 ≤ 0.1251`, with the debit left out of the row. -/
def owing : Page := lone (27*10^12*Axes.S*den) (35*10^14) o
theorem debit_false : ¬ Claim den (col 35) owing 0 := unpaid_line (by decide +kernel)
theorem debit_low : verdict 1 den (col 35) owing {honest den (col 35) owing [] with debit := 0} =
    ([.tied,.lanes],false) := by decide +kernel

/-- Score +0.1 stored as 0, then as −0.1. The claim is `0.1225 * exp(0.1) ≤ 0.1251`. -/
def warm : Page := lone 0 (35*10^14) (o+10^7)
theorem score_false : ¬ Claim den (col 35) warm 0 := unpaid_line (by decide +kernel)
theorem score_low : verdict 1 den (col 35) warm {honest den (col 35) warm [] with score := 32*D} =
      ([.tied,.lanes],false) ∧
    verdict 1 den (col 35) warm {honest den (col 35) warm [] with score := 319000000000000000} =
      ([.tied,.lanes],false) := by decide +kernel

/-! ## One unit in the accepted page of four lanes. Every claim stays true -/

theorem unit_faults :
    verdict 4 den (col 35) good {goodRow 35 with rate := (goodRow 35).rate-1} =
      ([.rate],false) ∧
    verdict 4 den (col 35) good {goodRow 35 with credit := (goodRow 35).credit+1} =
      ([.tied],true) ∧
    verdict 4 den (col 35) good {goodRow 35 with debit := (goodRow 35).debit-2^704} =
      ([.tied],true) ∧
    verdict 4 den (col 35) good {goodRow 35 with budget := (goodRow 35).budget-1} =
      ([.tied],true) ∧
    verdict 4 den (col 35) good {goodRow 35 with score := (goodRow 35).score-2^59} =
      ([.tied],true) := by decide +kernel

end
end Domino.Shard.Cut.Reject
