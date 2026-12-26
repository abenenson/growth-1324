module

public import Growth1324.Lower.Finite.Pages.Grid.RoundedQuotients

/-! Horner steps over a variable unit, for the same reason as in `Growth1324.Lower.Finite.Pages.Grid.Steps.SquareStep`. -/
@[expose] public section
namespace Domino.Shard
open Domino.Matched

def hornerWith (u x : Nat) (up : Bool) : Nat → Nat → Nat
  | 0, y => y
  | k+1, y =>
    let d := (k+1)*64*u
    hornerWith u x up k (u + if up then ceilDiv (x*y) d else x*y/d)

theorem horner_base (u x : Nat) (up : Bool) (n y : Nat) :
    hornerWith u x up n y = Checker.hornerBase u (64*u) up x n y := by
  induction n generalizing y with
  | zero => rw [hornerWith, Checker.hornerBase]
  | succ k ih =>
    simp only [hornerWith, Checker.hornerBase, ih, ceil_eq, Nat.mul_comm x y, Nat.mul_assoc]

end Domino.Shard
