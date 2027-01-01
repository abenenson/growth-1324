module

public import Growth1324.Upper.Equations.Meaning.Climb

@[expose] public section

/-! # The masks for one size of forests

The kernel runs the moves from each size to the next one on the field numbers, and compares the bounds
`1/2 · (2/3)^a` with the table of the forests. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Growth1324.Upper

theorem ups_ok : and (upsOK 12 9 1 Table.ups) (Nat.beq Table.ups.length 8) = true := by decide +kernel

/-- `1/2 · (2/3)^a` for a forest with a vertices, rounded down. -/
def halfPower (r : Row) : ℕ := Nat.div (Nat.mul 576460752303423488 (Nat.pow 2 r.size)) (Nat.pow 3 r.size)

theorem half_ok : tableIs 9 576460752303423488 halfPower (Table.halfPowers Table.onesBySize 0 0) = true := by
  decide +kernel

end Growth1324.Upper
