module

/-! # Integer score checks

The checker uses units of 10⁻¹⁶ for budgets and 10⁻⁸ for the two coordinates.
`early` makes two score comparisons, using `a` for the empty profile and `b` for the singleton. These
are necessary checks on the data, independent of the remaining profiles.
-/
@[expose] public section
namespace Domino.Checker

/-- One representative's budget and signed score coordinates. -/
structure Mark where
  budget : Nat
  x : Int
  y : Int

def scale : Nat := 10000000000000000

def ceilDiv (a b : Nat) := (a + b - 1) / b

def hornerBase (unit base : Nat) (pos : Bool) (v : Nat) : Nat → Nat → Nat
  | 0, y => y
  | k+1, y =>
    let a := y*v
    let b := (k+1)*base
    hornerBase unit base pos v k (unit + if pos then ceilDiv a b else a/b)

def horner := hornerBase scale 640000000000000000

def squareBase (unit : Nat) : Nat → Nat → Nat
  | 0, y => y
  | k+1, y => squareBase unit k (ceilDiv (y*y) unit)

def square := squareBase scale

/-- Integer expression used in the exponential comparison. -/
def expGrid (x : Int) : Nat :=
  square 6 (if x < 0 then
    ceilDiv (scale*scale) (horner false x.natAbs 12 0)
  else horner true x.natAbs 13 (scale+scale))

def dot (a b : Mark) : Int := a.x*b.x + a.y*b.y

def rhs (a b : Mark) := a.budget*b.budget*expGrid (dot a b)

/-- Compare at the original common denominator. -/
def pair (a b : Mark) (lhs : Nat) : Bool :=
  decide ((dot a b).natAbs ≤ 320000000000000000) &&
    decide (rhs a b ≤ lhs * scale * scale)

def iterateRoot (g : Nat) : Nat → Nat
  | 0 => scale
  | k+1 => let r := iterateRoot g k; scale + r*r/g

/-- Early checks for a target in hundred-thousandths, including a fixed
point test on the lower iterate and the upper quadratic test. -/
def early (target : Nat) (a b : Mark) : Bool :=
  let g := target * 100000000000
  let r := iterateRoot g 32
  let u := r + 3
  let raw := r*scale/(g-r)
  let one := (r+r*r/(g-r-r))*scale/(g-r)
  decide (1000000 < target ∧ target ≤ 1200000) &&
  decide (r = scale + r*r/g ∧ u*u ≤ g*(u-scale) ∧ u+u < g) &&
  pair a a (raw + raw*raw/scale) && pair b a (one + one*raw/scale)

end Domino.Checker
