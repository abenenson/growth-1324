module

public import Growth1324.Lower.Finite.Pages.Grid.RoundedQuotients

/-! # Repeated squaring over a variable unit

`Matched.squares` fixes the unit at `10^16`. Its automatic step equation makes
the kernel compare `y` with a quotient by that number, which it then tries to
unfold. The copy here has a variable unit, so that comparison stops at once.
-/
@[expose] public section
namespace Domino.Shard
open Domino.Matched

def squaresWith (u : Nat) : Nat → Nat → Nat
  | 0, y => y
  | k+1, y => squaresWith u k (ceilDiv (y*y) u)

theorem squares_base (u n y : Nat) : squaresWith u n y = Checker.squareBase u n y := by
  induction n generalizing y with
  | zero => rw [squaresWith, Checker.squareBase]
  | succ k ih => rw [squaresWith, Checker.squareBase, ih, ceil_eq]

end Domino.Shard
