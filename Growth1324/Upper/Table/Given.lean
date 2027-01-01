module

public import Growth1324.Upper.Table.Commands

@[expose] public section

/-! # The table

`data/upper-table.json` holds the numbers `s`, `u`, `t`, for each of the 512 states the probability `q`, the
number `h` and the price `r`, and the bound `1197/100`. All but the bound are multiples of
`2^(-26)`. The table is given. This module proves the inequalities between its entries. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Growth1324.Upper.Table

given_table "data/upper-table.json"

noncomputable def givenAlpha : Nat := Nat.sub unit26 givenS

/-- The conditions on the numbers at the state `i`, all multiplied by powers of `2^26`:
`0 < q ≤ 0.52`, `0 < r ≤ 1`, `0 < h`, `q h ≥ u r h(opened i)`, `(1 - q) h ≥ t h(closed i)` and
`s (1 - q) + q / 4 ≤ 1 / 2`. -/
def stateOK (s u t : Nat) (q h r : Nat → Nat) (i : Nat) : Bool :=
  and (and (and (Nat.blt 0 (q i)) (Nat.ble (100 * q i) (52 * unit26)))
      (and (and (Nat.blt 0 (r i)) (Nat.ble (r i) unit26)) (Nat.blt 0 (h i))))
    (and (and (Nat.ble (u * r i * h (opened i)) (unit26 * q i * h i))
        (Nat.ble (t * h (closed i)) ((unit26 - q i) * h i)))
      (Nat.ble (4 * s * (unit26 - q i) + unit26 * q i) (2 * unit26 * unit26)))

/-- `p 0, …, p (n - 1)` are all true. -/
def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, p => and (allBelow n p) (p n)

/-- The conditions hold at all states, and the price at the state 0 is 1. -/
theorem states_ok : and (Nat.beq (givenR.get 0) unit26)
    (allBelow 512 (stateOK givenS givenU givenT givenQ.get givenH.get givenR.get)) = true := by
  decide +kernel

/-- `0.39 ≤ 1 - s ≤ 0.4`, and `1 / ((1 - s) s u t)` is less than the bound. -/
theorem numbers_ok : and (Nat.ble givenS unit26)
    (and (and (Nat.ble (39 * unit26) (100 * givenAlpha)) (Nat.ble (100 * givenAlpha) (40 * unit26)))
      (Nat.blt (givenBelow * unit26 ^ 4) (givenAbove * givenAlpha * givenS * givenU * givenT))) =
    true := by
  decide +kernel

/-- The bound of the table is `1197/100`. -/
theorem bound_is : givenAbove = 1197 ∧ givenBelow = 100 := by decide +kernel

end Growth1324.Upper.Table
