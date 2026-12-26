module

public import Growth1324.Lower.JoiningCell.Integers.UnrolledTest

/-! # Piecewise linear majorant at 4096 integer knots

Compute only the knots that are queried, with a normalized argument
for sharing between adjacent cells. The comparison retains the
common denominator. The fixed precision Taylor computation remains
available outside the grid and near a tight constraint.
-/
@[expose] public section
namespace Domino.Checker.Chord

def step : Nat := 25000000000000
def shift : Int := 20000000000000000
def knot (i : Nat) : Int := (i : Int) * step - shift
def point (i : Nat) := fastGrid (knot i)

def index (x : Int) := (x + shift).toNat / step
def rem (x : Int) := (x + shift).toNat % step

def segment (i t : Nat) :=
  Nat.add (Nat.mul (Nat.sub step t) (point i)) (Nat.mul t (point i.succ))

def value (x : Int) : Nat :=
  Nat.casesOn (motive := fun _ ↦ Nat) (index x)
    (segment 0 (rem x)) (fun n ↦ segment n.succ (rem x))

def test (a b : Mark) (lhs : Nat) :=
  let x := dot a b
  decide (-shift ≤ x) && decide (index x < 4095) &&
    decide (a.budget*b.budget*value x ≤ lhs*scale*scale*step)

def check (a b : Mark) (lhs : Nat) :=
  test a b lhs || fastPair a b lhs

end Domino.Checker.Chord
