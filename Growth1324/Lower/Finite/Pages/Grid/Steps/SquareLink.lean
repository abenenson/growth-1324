module

public import Growth1324.Lower.Finite.Pages.Grid.Steps.SquareStep

/-! # The squaring in use is the copy at its own unit

The equation is between functions, with no argument applied. Both sides have
the same body with the constant `D` in the same places, so `D` is never unfolded.
-/
@[expose] public section
namespace Domino.Shard
open Domino.Matched

attribute [local irreducible] Domino.Matched.D Domino.Matched.ceilDiv

set_option smartUnfolding false in
theorem squares_link : squares = squaresWith D := by
  delta squares squaresWith
  rfl

theorem squares_eq (n y : Nat) : squares n y = Checker.squareBase D n y :=
  (congrFun (congrFun squares_link n) y).trans (squares_base D n y)

end Domino.Shard
