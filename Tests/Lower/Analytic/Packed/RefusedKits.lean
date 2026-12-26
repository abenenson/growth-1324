module

public import Growth1324.Lower.Analytic.Slope.Packed.Cells.OtherSites

/-! # Controls: the changed kits, and the size that is too large

Requires `autoImplicit = false`. The price `x` is an exact decimal and its literal has radius one. So a center one unit
lower, or a radius one unit smaller, no longer covers it. The modules `Tests.Lower.Analytic.Packed.WrongUnit` and
`Tests.Lower.Analytic.Packed.MissingEntry` evaluate the checks for these kits. A label with 19 vertices fails
the strict size bound `nodes f < 19` for the red root with 19 coefficients. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Checker.Direct.Cuts
noncomputable section

/-- The center of `x` is one unit lower. -/
def lowered (z : Kit) : Kit := {z with x := {z.x with x := z.x.x-1}}
/-- The radius of the constant coefficient of `x` is one unit smaller. -/
def thinned (z : Kit) : Kit := {z with x := {z.x with r := z.x.r-1}}
/-- The first entry of `last` is missing. -/
def shortened (z : Kit) : Kit := {z with last := z.last.tail}

/-- A row of `n` leaves. -/
def leaves : ℕ → Forest
  | 0 => .nil
  | n+1 => .node .nil (leaves n)

theorem nodes_leaves (n : ℕ) : nodes (leaves n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0+nodes (leaves n)+1 = n+1
    rw [ih,Nat.zero_add]

/-- One vertex too many for the length 19 of the red root, and the largest size that is allowed. -/
theorem size_refused : ¬nodes (leaves 19) < 19 ∧ nodes (leaves 18) < 19 := by
  rw [nodes_leaves,nodes_leaves]
  decide

end
end Domino.Motif.Eight.Arith.Pack
