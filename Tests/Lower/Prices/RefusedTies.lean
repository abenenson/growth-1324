module

public import Growth1324.Lower.Finite.Pages.Quotes.RowTies

/-! # Controls for the ties

Every value was worked by hand.

`divided` is the stored price test with `expUp`. Several refusals below have companion tests on the stored
numbers showing that the stored price passes. No certified bank is needed here.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut.Refuse
open Domino.Matched
open Axes (S blocks)

/-- Score zero, offset by 32 units. -/
def top : Nat := 320000000000000000

/-- The row rate whose stored rate is one: `step * D = cut`. -/
def step : Nat := D*2^17

theorem step_unit : step*D = cut*1 := by decide +kernel

/-- One unlisted lane. -/
def lone (r rate : Nat) (x : Cell) (u : Raw) : Bool :=
  ties 1 r 1 rate (fun _ ↦ x) [] (fun _ ↦ u)

/-! ## Accepted -/

/-- Cost 2, debit 1, credit 4 and a remainder. -/
theorem small_ok : lone (2*step) 2 ⟨4,1,1,top⟩ ⟨4*cut+1,cut,1,0⟩ = true := by decide +kernel
theorem small_paid : divided 2 ⟨4,1,1,top⟩ 0 = true := by decide +kernel

/-- One unit below a stored credit the tie fails, and the present test still decides. -/
theorem edge_untied : tied ⟨4,1,1,top⟩ ⟨4*cut-1,cut,1,0⟩ = false := by decide +kernel
theorem edge_ok : lone (2*step) 2 ⟨4,1,1,top⟩ ⟨4*cut-1,cut,1,0⟩ = true := by decide +kernel

/-- Exact equality on a listed lane. -/
theorem equal_ok : ties 1 (3*step) 1 3 (fun _ ↦ ⟨3,0,1,top⟩) [0] (fun _ ↦ ⟨3*cut,0,1,0⟩) =
    true := by decide +kernel

/-! ## One wrong field, with a false claim -/

/-- Rate 4 stored as 2. The claim is `4 ≤ 3`. -/
theorem rate_low : lone (4*step) 2 ⟨3,0,1,top⟩ ⟨3*cut,0,1,0⟩ = false := by decide +kernel
theorem rate_low_paid : divided 2 ⟨3,0,1,top⟩ 0 = true := by decide +kernel

/-- Credit 3/2 stored as 2, at score 0.6. The claim is `1.822 ≤ 1.5`. -/
theorem credit_high : lone step 1 ⟨2,0,1,top+6000000000000000⟩
    ⟨3*(D^2*2^16),0,1,6000000000000000⟩ = false := by decide +kernel
theorem credit_high_paid : divided 1 ⟨2,0,1,top+6000000000000000⟩ 6000000000000000 = true := by
  decide +kernel

/-- Debit 4 stored as 2. The claim is `5 ≤ 4`. -/
theorem debit_low : lone step 1 ⟨4,2,1,top⟩ ⟨4*cut,4*cut,1,0⟩ = false := by decide +kernel
theorem debit_low_paid : divided 1 ⟨4,2,1,top⟩ 0 = true := by decide +kernel

/-- Debit 3 above credit 2 at rate zero. A truncated difference would hide it. -/
theorem net_refused : lone 0 0 ⟨0,0,1,top⟩ ⟨2*cut,3*cut,1,0⟩ = false := by decide +kernel
theorem net_paid : divided 0 ⟨0,0,1,top⟩ 0 = true := by decide +kernel

/-- Budget 3 stored as 1. The claim is `3 ≤ 2`. -/
theorem budget_low : lone step 1 ⟨2,0,1,top⟩ ⟨2*cut,0,3,0⟩ = false := by decide +kernel
theorem budget_low_paid : divided 1 ⟨2,0,1,top⟩ 0 = true := by decide +kernel

/-- Score 1 stored as 0, then with its sign reversed. The claim is `2.718 ≤ 2`. -/
theorem score_low : lone step 1 ⟨2,0,1,top⟩ ⟨2*cut,0,1,10000000000000000⟩ = false := by
  decide +kernel
theorem score_flipped : lone step 1 ⟨2,0,1,seat (-10000000000000000)⟩
    ⟨2*cut,0,1,10000000000000000⟩ = false := by decide +kernel
/-- The lane with the other sign is true and passes. -/
theorem score_down : lone step 1 ⟨2,0,1,seat (-10000000000000000)⟩
    ⟨2*cut,0,1,-10000000000000000⟩ = true := by decide +kernel

/-- Listing a lane does not excuse it. -/
theorem listed_refused : ties 1 step 1 1 (fun _ ↦ ⟨2,0,1,top⟩) [0] (fun _ ↦ ⟨2*cut,0,3,0⟩) =
    false := by decide +kernel

/-- One tick above 32 units, at rate zero. -/
theorem range_refused : alone 0 ⟨1,0,0,320000000000000001⟩ = false := by decide +kernel

/-! ## Overflow -/

/-- A credit of `2^353` packed honestly at stride 352 lands in the next lane. -/
def spill : Nat := blocks (fun j ↦ if j == 0 then 2^353 else 0) 352 2

theorem spill_lanes : field spill 352 0 = 0 ∧ field spill 352 1 = 2 := by decide +kernel
/-- The page equality holds, so it does not catch the overflow. -/
theorem spill_page : blocks (fun j ↦ field spill 352 j) 352 2 = spill := by decide +kernel
theorem spill_paid : divided 1 ⟨field spill 352 1,0,1,top⟩ 0 = true := by decide +kernel
/-- Lane 0 is listed. With lane 1 claiming `1 ≤ 0`, the two-lane test fails. -/
theorem spill_refused : ties 1 step 2 1 (fun j ↦ ⟨field spill 352 j,0,j,top⟩) [0]
    (fun j ↦ if j == 0 then ⟨2^353*cut,0,0,0⟩ else ⟨0,0,1,0⟩) = false := by decide +kernel

/-- A budget of `2^54+1` reads back as 1 from its 54-bit lane. -/
theorem budget_spill : field (2^54+1) 54 0 = 1 ∧
    lone step 1 ⟨2,0,field (2^54+1) 54 0,top⟩ ⟨2*cut,0,2^54+1,0⟩ = false := by decide +kernel

/-- Score 32 does not fit the 59-bit lane, and its remainder is refused. -/
theorem score_spill : field (seat 320000000000000000) 59 0 = 63539247696576512 ∧
    tied ⟨2,0,1,field (seat 320000000000000000) 59 0⟩ ⟨2*cut,0,1,320000000000000000⟩ = false := by
  decide +kernel

/-- The width check of `Tier.Cost.fitsOk`. -/
def rateFits (rate : Nat) : Bool := Nat.blt rate (2^239)

/-- Every tie of this row holds, and lane 0 is false. `wide_open` in `Tests.Lower.Prices.WidthTest` shows that the guard row
of the bulk reader borrows and accepts it, so the width check must stay beside the ties. -/
theorem wide_tied : ties 1 (step*(2^351+1)) 2 (2^351+1)
    (fun j ↦ if j == 0 then ⟨0,0,1,0⟩ else ⟨1,0,0,0⟩) [1]
    (fun j ↦ if j == 0 then ⟨0,0,1,-320000000000000000⟩ else ⟨cut,0,0,-320000000000000000⟩) =
      true := by decide +kernel
theorem wide_false : divided (2^351+1) ⟨0,0,1,0⟩ (-320000000000000000) = false := by
  decide +kernel
theorem wide_refused : rateFits (2^351+1) = false := by decide +kernel

/-! ## A page at real scale -/

/-- The common denominator of the pages below. -/
def den : Nat := 98875010000000001

/-- A positive channel worth 0.1251. -/
def plus : Nat := 1251*10^12*S*den

def col (b : Nat) : Column := ⟨b,100000000,0,0,[]⟩
/-- One lane with negative channel `q`, budget `b` and stored coordinate `x`. -/
def page (q b x : Nat) : Page := ⟨1,plus,q,b,x,2^63,0⟩
def raw (q b x : Nat) : Raw := ofPage den (col b) (page q b x) 0
def cell (q b x : Nat) : Cell := (raw q b x).cell (storedDebit (field q 192 0))
def run (q b x : Nat) : Bool :=
  pageTies den (col b) (page q b x) (storedRate b den) (fun _ ↦ cell q b x) []

/-- Budgets 0.35: `0.1225 ≤ 0.1251`. -/
theorem real_ok : run 0 (35*10^14) (2^63) = true ∧
    divided (storedRate (35*10^14) den) (cell 0 (35*10^14) (2^63)) 0 = true ∧
      rateFits (storedRate (35*10^14) den) = true := by decide +kernel

/-- Budgets 0.36: `0.1296 ≤ 0.1251` is false. The stored cell is tied even though the price fails. -/
theorem real_high : run 0 (36*10^14) (2^63) = true ∧
    divided (storedRate (36*10^14) den) (cell 0 (36*10^14) (2^63)) 0 = false ∧
      alone (rowRate (36*10^14) den) (raw 0 (36*10^14) (2^63)) = false := by decide +kernel

/-- A debit of 0.0025 is paid and one of 0.0027 is not. -/
theorem real_debit :
    divided (storedRate (35*10^14) den)
      (cell (25*10^12*S*den) (35*10^14) (2^63)) 0 = true ∧
    divided (storedRate (35*10^14) den)
      (cell (27*10^12*S*den) (35*10^14) (2^63)) 0 = false := by decide +kernel

/-- Score +0.1 is refused. Its stored cell with the sign reversed would be accepted. -/
theorem real_sign :
    alone (rowRate (35*10^14) den) (raw 0 (35*10^14) (2^63+10^7)) = false ∧
    divided (storedRate (35*10^14) den) (cell 0 (35*10^14) (2^63-10^7)) (-1000000000000000) =
      true ∧
    tied (cell 0 (35*10^14) (2^63-10^7)) (raw 0 (35*10^14) (2^63+10^7)) = false := by
  decide +kernel

/-! ## Factors of `D`, the denominator and the cap -/

/-- A stored rate that lacks the second factor of `D`, at unit budgets. -/
theorem factor_refused : Nat.ble (rowRate D den*D) (cut*(2^72*den)) = false := by decide +kernel

/-- One factor of `D` and the divisor `2^49`: the width passes and the rate test refuses. -/
theorem legacy_refused : rateFits (rowRate D den/2^49) = true ∧
    Nat.ble (rowRate D den*D) (2^49*(rowRate D den/2^49)) = false := by decide +kernel

/-- Unit budgets and no credit. -/
def zeroPage : Page := ⟨1,0,0,D,2^63,2^63,0⟩

/-- Every other test of the row passes at `den = 0`. -/
theorem zero_open : ties 1 (rowRate D 0) 1 0 (fun _ ↦ ⟨0,0,D,top⟩) []
    (ofPage 0 (col D) zeroPage) = true := by decide +kernel
theorem zero_row : pageTies 0 (col D) zeroPage 0 (fun _ ↦ ⟨0,0,D,top⟩) [] = false :=
  zero_refused _ _ _ _ _ _

/-- The cap of `QuoteTie` must read the unrounded credit. -/
theorem cap_floor : Nat.ble ((2*cut-1)/cut) 1 = true ∧ Nat.ble (2*cut-1) (cut*1) = false := by
  decide +kernel

end Domino.Shard.Cut.Refuse
