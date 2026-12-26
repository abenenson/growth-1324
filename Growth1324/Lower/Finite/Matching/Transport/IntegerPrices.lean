module

public import Growth1324.Lower.JoiningCell.Integers.ScoreTest

/-! # Integer comparisons for the class transport inequality

Each row contains upper prices at −3/4 and 5/4, in billionths. The
nonzero products use an exponential check. Zero products use `5*l*l ≤ p`. Both quadratic tests
use the same prices for both endpoints of a correlation interval.
-/
@[expose] public section
namespace Domino.Transport.Grid
open Checker

abbrev Prices := List (Nat × Nat)
def pair (ps : Prices) (i : Nat) := ps[i]?.getD (0,0)

def M : Int := 10240000
def K : Int := 1000000000

def argument (l : Nat) (z : Int) (p : Nat) : Int :=
  -((scale:Int) * (M*p*z*z + (l:Int)*z*K*1024^2) / ((M+(l:Int)*z)*K*1024^2))

def guard (l : Nat) (z : Int) (p : Nat) : Bool :=
  if z = 0 then decide (5*l*l ≤ p) else
  let a := M+(l:Int)*z
  let s := argument l z p
  decide (0 < a) && decide (s.natAbs ≤ 320000000000000000) &&
    decide ((expGrid s:Int)*a ≤ (scale:Int)*M)

def gap (x i : Nat) : Int :=
  (x:Int)*10240 - (4252992 - 14320*(i:Int) + 125*(i:Int)*i)

def D (l x : Nat) (ps : Prices) (i j : Nat) : Int :=
  (l:Int)*x*x*(64*M*M) -
    ((64-(j:Int))*(pair ps i).1 + (j:Int)*(pair ps i).2)*(10*M*M) -
    (118*64*100000000)*gap x i*gap x j

def comparePair (d : Nat → Nat → Int) (i j : Nat) : Bool :=
  let h := d i j + d j i
  decide (0 ≤ h) || decide (h*h ≤ 4*d i i*d j j)

def endpoint (d : Nat → Nat → Int) : Bool :=
  (List.range 65).all fun i ↦
    decide (0 ≤ d i i) && (List.range i).all (comparePair d i)

def check (l x y : Nat) (ps : Prices) : Bool :=
  decide (0 < l ∧ 15*l < 160000) &&
    ((List.range 65).all fun i ↦
      guard l (((i:Int)-24)*(-24)) (pair ps i).1 &&
      guard l (((i:Int)-24)*40) (pair ps i).2) &&
    endpoint (D l x ps) && endpoint (D l y ps)

end Domino.Transport.Grid
