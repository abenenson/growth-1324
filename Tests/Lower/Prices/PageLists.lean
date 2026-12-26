module

public import Growth1324.Lower.Finite.Pages.Shards.GuardedShards
public import Tests.Lower.Pages.StoredRows

/-! # Hand controls that need no quote module

Every value below was worked out by hand from the definitions, and the kernel confirms
it.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut.BindHand
open Domino.Matched Domino.Tier Rows
open Axes (S)
noncomputable section

/-! ## The cap on the accepted page `good`, at the minimum and one tick below -/

/-- The raw cap of `QuoteTie` on lane `k` of `good`, at the quote `f`. -/
def capOk (f k : ℕ) : Bool :=
  Nat.ble (good.credit den (col 35) k) (f*(D^3*S*B*den) + good.debit k)

/-- The smallest quotes in ticks: 0.1251, then 0.1451 with the single sum, then 0.1226 less
the penalty on the debit, then 0.1251. -/
theorem good_caps : capOk 1251000000000000 0 = true ∧ capOk 1451000000000000 1 = true ∧
    capOk 1225999999624561 2 = true ∧ capOk 1251000000000000 3 = true := by decide +kernel

/-- One tick lower is refused in each lane, although the guard accepts the page. -/
theorem good_uncapped : capOk 1250999999999999 0 = false ∧ capOk 1450999999999999 1 = false ∧
    capOk 1225999999624560 2 = false ∧ capOk 1250999999999999 3 = false := by decide +kernel

/-! ## The divisor in the cap -/

/-- Unit budgets, net credit 1, quote of one tick. The credit divided by `cut` passes the
undivided cap, so `1 ≤ 10^-16` would be accepted. The raw credit is refused. -/
theorem stored_cap_open : Nat.ble (D*(D^3*S*B*1)/cut) (1*(D^3*S*B*1)) = true ∧
    Nat.ble (D*(D^3*S*B*1)) (1*(D^3*S*B*1)) = false := by decide +kernel

/-- With both sides divided, rounding the credit down still hides a raw excess of `S*B`. -/
theorem floor_cap_open :
    Nat.ble ((1251*10^12*(D^3*S*B*1) + S*B)/cut) (1251*10^12*(D*2^72*1)) = true ∧
    Nat.ble (1251*10^12*(D^3*S*B*1) + S*B) (1251*10^12*(D^3*S*B*1)) = false := by decide +kernel

/-! ## The list -/

/-- An index beyond the row is refused by the packed comparison. It is not ignored. -/
theorem beyond_refused : verdict 4 den (col 35) good {goodRow 35 with miss := [3,4]} =
    ([.bulk],false) := by decide +kernel

/-- A padding lane of zeros fails the packed comparison, because a lane word is at least one.
It has to be listed. -/
def padPage : Page := ⟨1,0,0,0,o,o,0⟩
theorem pad_unlisted : verdict 1 den (col 35) padPage (honest den (col 35) padPage []) =
    ([.bulk],false) := by decide +kernel
theorem pad_listed : verdict 1 den (col 35) padPage (honest den (col 35) padPage [0]) =
    ([],true) := by decide +kernel

/-! ## Scores -/

/-- One tick below −32 units is refused even when the lane is listed. `Limits.low_refused`
has the unlisted case. -/
theorem low_listed : verdict 1 1 plain (seatPage (o-320000000000000001))
    (honest 1 plain (seatPage (o-320000000000000001)) [0]) = ([.range,.lanes],false) := by
  decide +kernel

end
end Domino.Shard.Cut.BindHand
