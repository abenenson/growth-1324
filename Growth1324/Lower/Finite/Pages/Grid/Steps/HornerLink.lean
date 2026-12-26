module

public import Growth1324.Lower.Finite.Pages.Grid.Steps.HornerStep

/-! The Horner loop in use is the copy at its own unit. See `Growth1324.Lower.Finite.Pages.Grid.Steps.SquareLink`. -/
@[expose] public section
namespace Domino.Shard
open Domino.Matched

attribute [local irreducible] Domino.Matched.D Domino.Matched.ceilDiv

set_option smartUnfolding false in
theorem horner_link : horner = hornerWith D := by
  delta horner hornerWith
  rfl

theorem horner_eq (x : Nat) (up : Bool) (n y : Nat) :
    horner x up n y = Checker.hornerBase D (64*D) up x n y :=
  (congrFun (congrFun (congrFun (congrFun horner_link x) up) n) y).trans (horner_base D x up n y)

end Domino.Shard
