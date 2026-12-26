module

public import Growth1324.Lower.JoiningCell.Integers.ScoreTest

/-! # Fixed-length evaluation of the score comparison

Specialize the Horner steps and repeated squaring so that reduction only
needs arithmetic primitives in the Horner and squaring steps.
-/
@[expose] public section
namespace Domino.Checker

def positiveGrid (v : Nat) : Nat :=
  let y := 20000000000000000
  let y := Nat.add 10000000000000000
    (Nat.div (Nat.sub (Nat.add (Nat.mul y v) 8320000000000000000) 1) 8320000000000000000)
  let y := Nat.add 10000000000000000
    (Nat.div (Nat.sub (Nat.add (Nat.mul y v) 7680000000000000000) 1) 7680000000000000000)
  let y := Nat.add 10000000000000000
    (Nat.div (Nat.sub (Nat.add (Nat.mul y v) 7040000000000000000) 1) 7040000000000000000)
  let y := Nat.add 10000000000000000
    (Nat.div (Nat.sub (Nat.add (Nat.mul y v) 6400000000000000000) 1) 6400000000000000000)
  let y := Nat.add 10000000000000000
    (Nat.div (Nat.sub (Nat.add (Nat.mul y v) 5760000000000000000) 1) 5760000000000000000)
  let y := Nat.add 10000000000000000
    (Nat.div (Nat.sub (Nat.add (Nat.mul y v) 5120000000000000000) 1) 5120000000000000000)
  let y := Nat.add 10000000000000000
    (Nat.div (Nat.sub (Nat.add (Nat.mul y v) 4480000000000000000) 1) 4480000000000000000)
  let y := Nat.add 10000000000000000
    (Nat.div (Nat.sub (Nat.add (Nat.mul y v) 3840000000000000000) 1) 3840000000000000000)
  let y := Nat.add 10000000000000000
    (Nat.div (Nat.sub (Nat.add (Nat.mul y v) 3200000000000000000) 1) 3200000000000000000)
  let y := Nat.add 10000000000000000
    (Nat.div (Nat.sub (Nat.add (Nat.mul y v) 2560000000000000000) 1) 2560000000000000000)
  let y := Nat.add 10000000000000000
    (Nat.div (Nat.sub (Nat.add (Nat.mul y v) 1920000000000000000) 1) 1920000000000000000)
  let y := Nat.add 10000000000000000
    (Nat.div (Nat.sub (Nat.add (Nat.mul y v) 1280000000000000000) 1) 1280000000000000000)
  let y := Nat.add 10000000000000000
    (Nat.div (Nat.sub (Nat.add (Nat.mul y v) 640000000000000000) 1) 640000000000000000)
  y

def negativeGrid (v : Nat) : Nat :=
  let y := 0
  let y := Nat.add 10000000000000000 (Nat.div (Nat.mul y v) 7680000000000000000)
  let y := Nat.add 10000000000000000 (Nat.div (Nat.mul y v) 7040000000000000000)
  let y := Nat.add 10000000000000000 (Nat.div (Nat.mul y v) 6400000000000000000)
  let y := Nat.add 10000000000000000 (Nat.div (Nat.mul y v) 5760000000000000000)
  let y := Nat.add 10000000000000000 (Nat.div (Nat.mul y v) 5120000000000000000)
  let y := Nat.add 10000000000000000 (Nat.div (Nat.mul y v) 4480000000000000000)
  let y := Nat.add 10000000000000000 (Nat.div (Nat.mul y v) 3840000000000000000)
  let y := Nat.add 10000000000000000 (Nat.div (Nat.mul y v) 3200000000000000000)
  let y := Nat.add 10000000000000000 (Nat.div (Nat.mul y v) 2560000000000000000)
  let y := Nat.add 10000000000000000 (Nat.div (Nat.mul y v) 1920000000000000000)
  let y := Nat.add 10000000000000000 (Nat.div (Nat.mul y v) 1280000000000000000)
  let y := Nat.add 10000000000000000 (Nat.div (Nat.mul y v) 640000000000000000)
  ceilDiv 100000000000000000000000000000000 y

def squareSix (v : Nat) :=
  let y := v
  let y := Nat.div (Nat.sub (Nat.add (Nat.mul y y) 10000000000000000) 1) 10000000000000000
  let y := Nat.div (Nat.sub (Nat.add (Nat.mul y y) 10000000000000000) 1) 10000000000000000
  let y := Nat.div (Nat.sub (Nat.add (Nat.mul y y) 10000000000000000) 1) 10000000000000000
  let y := Nat.div (Nat.sub (Nat.add (Nat.mul y y) 10000000000000000) 1) 10000000000000000
  let y := Nat.div (Nat.sub (Nat.add (Nat.mul y y) 10000000000000000) 1) 10000000000000000
  let y := Nat.div (Nat.sub (Nat.add (Nat.mul y y) 10000000000000000) 1) 10000000000000000
  y

def fastGrid (x : Int) :=
  squareSix (if x < 0 then negativeGrid x.natAbs else positiveGrid x.natAbs)

theorem fastGrid_eq (x : Int) : fastGrid x = expGrid x := by
  have dv (a b : Nat) : Nat.div a b = a / b := rfl
  have p (v : Nat) : positiveGrid v = horner true v 13 (scale+scale) := by
    simp only [dv, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, ceilDiv, positiveGrid, horner,
      hornerBase, scale, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd]
  have n (v : Nat) : negativeGrid v = ceilDiv (scale*scale) (horner false v 12 0) := by
    simp only [dv, Nat.add_eq, Nat.mul_eq, ceilDiv, negativeGrid, horner,
      hornerBase, scale, Bool.false_eq_true, ↓reduceIte,
      Nat.reduceMul, Nat.reduceAdd]
  have s (v : Nat) : squareSix v = square 6 v := by
    simp only [dv, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, ceilDiv, squareSix, square,
      squareBase, scale]
  rw [fastGrid,expGrid,s,p,n]

def fastRhs (a b : Mark) := a.budget*b.budget*fastGrid (dot a b)

theorem fastRhs_eq (a b : Mark) : fastRhs a b = rhs a b := by
  rw [fastRhs,fastGrid_eq,rhs]

def fastPair (a b : Mark) (lhs : Nat) : Bool :=
  decide ((dot a b).natAbs ≤ 320000000000000000) &&
    decide (fastRhs a b ≤ lhs * scale * scale)

theorem fastPair_eq (a b : Mark) (lhs : Nat) : fastPair a b lhs = pair a b lhs := by
  rw [fastPair, fastRhs_eq, pair]

end Domino.Checker
