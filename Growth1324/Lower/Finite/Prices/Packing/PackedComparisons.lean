module

public import Growth1324.Lower.Finite.Prices.Packing.SharedPages

/-! # Matched scalar and packed price comparisons

Use the same signed path expansion and upward Horner control in all
three readers. The direct empty price uses the finer directed axis.
A comparison of integer endpoints is separate from the analytic
transfer from the generating series.
-/
@[expose] public section
namespace Domino.Matched
open Axes

def D : Nat := 10^16
def T : Nat := 10^24
def B : Nat := 2^52
def penalty := (129*B + (K-129)-1)/(K-129)
def ceilDiv (x y : Nat) := (x+y-1)/y

def horner (x : Nat) (up : Bool) : Nat → Nat → Nat
  | 0, y => y
  | k+1, y =>
    let d := (k+1)*64*D
    horner x up k (D + if up then ceilDiv (x*y) d else x*y/d)

def squares : Nat → Nat → Nat
  | 0, y => y
  | k+1, y => squares k (ceilDiv (y*y) D)

def expUp (z : Int) :=
  let y := if z < 0 then ceilDiv (D*D) (horner z.natAbs false 12 0)
           else horner z.natAbs true 13 (2*D)
  squares 6 y

structure Offer where
  axis : View
  ways : View
  budget : View
  x : Nat → Int
  y : Nat → Int
  stages : Nat

namespace Offer
variable (o : Offer) (a : Axes)

def axisAt (up : Bool) (i : Nat) (_ : Nat) :=
  field (o.axis i) 128 (if up then 1 else 0)

def denom (up : Bool) := a.num*T/a.den - o.axisAt up 0 0

def alpha (up : Bool) (i : Nat) :=
  let x := o.axisAt up i 0 * D
  if up then ceilDiv x (o.denom a up) else x / o.denom a up

def axisOK :=
  let r := o.axisAt false 0 0
  let u := o.axisAt true 0 0
  let g := a.num*T/a.den
  a.num*T == g*a.den && T ≤ r && r ≤ u && 2*u < g &&
    g*(r-T) ≤ r*r && u*u ≤ g*(u-T) &&
    [false,true].all fun up ↦ every (a.h-1) fun k ↦
      force (k+1) fun i ↦ a.round (o.axisAt up) up i 0

def paths (i : Nat) :=
  D + sum (fun k ↦ o.alpha a false (a.addr i 3 (k+1)) * o.ways (a.addr i 2 (k+1)))
    (a.size i) / D

def promote (i : Nat) := if i == 0 then 0 else a.addr i 2 1

/-- One isolated empty term and the available complete prefixes. -/
def terms (i : Nat) :=
  (0,o.ways (promote a i)) ::
    (List.range (a.size i)).filterMap fun k ↦
      let j := a.addr i 0 (k+1)
      if j < a.w then some (j,o.ways (a.addr i 2 (k+1))) else none

def prepared :=
  o.stages ≤ 8 && a.w ≤ 2^o.stages && o.axisOK a &&
    every a.w fun i ↦
      o.ways i == o.paths a i && o.budget i > 0 &&
      ((o.terms a i).map Prod.snd).sum < 2^62

def singles (i : Nat) :=
  ((o.terms a i).map fun e ↦
    e.2 * (o.alpha a false e.1 -
      if e.1 == 0 then 0 else o.alpha a true (promote a e.1))).sum

/-- The negative channel skips the empty key. Each channel is bounded
by the total path weight times any uniform upper bound for the sampled values of `f`. -/
def contract (i : Nat) (neg : Bool) (f : Nat → Nat) :=
  ((o.terms a i).map fun e ↦
    if neg && e.1 == 0 then 0
    else Nat.mul e.2 (force (if neg then promote a e.1 else e.1) f)).sum

def left (v : Matrix) (i : Nat) (neg : Bool) (j : Nat) :=
  o.contract a i neg fun k ↦ v k j

def scalar (v : Matrix) (i j : Nat) (minus : Bool) :=
  o.contract a j false (o.left a v i minus) +
    o.contract a j true (o.left a v i (!minus))

def lane := 192

def bank (v : Matrix) (j : Nat) := blocks (v j) lane a.w

def wideLeft (v : Matrix) (neg : Bool) (i : Nat) :=
  if i < a.w then o.contract a i neg (bank a v) else 0

/-- Swap one row bit with one column bit per stage, using two blocks
of 2^k entries at a time. Lanes stay in their original bit order. -/
def swap (n : Nat) (row : Nat → Nat) : Nat → Nat → Nat
  | 0, i => row i
  | k+1, i =>
    let d := 2^k
    let b := lane*d
    let j := i ^^^ d
    let x := swap n row k i
    let y := force j (swap n row k)
    let mask := (2^(lane*n)-1)/(2^b+1)
    if i &&& d == 0 then (x &&& mask) + ((y &&& mask) <<< b)
    else ((y >>> b) &&& mask) + (((x >>> b) &&& mask) <<< b)

def column (v : Matrix) (fast neg : Bool) (j : Nat) :=
  let row := o.wideLeft a v neg
  if fast then swap (2^o.stages) row o.stages j
  else blocks (fun i ↦ field (row i) lane j) lane a.w

def wide (v : Matrix) (fast : Bool) (j : Nat) (minus : Bool) :=
  o.contract a j false (o.column a v fast minus) +
    o.contract a j true (o.column a v fast (!minus))

def answer (cache : View) (mode i j : Nat) (minus : Bool) :=
  let v := value cache
  if mode == 0 then o.scalar a v i j minus
  else field (o.wide a v (mode == 2) j minus) lane i

def score (i j : Nat) := o.x i*o.x j + o.y i*o.y j

def demand (i j : Nat) := o.budget i*o.budget j*expUp (o.score i j)

def empty :=
  let x := o.alpha a false 0
  Nat.ble (o.demand 0 0) ((x+x*x/D)*D^2)

def enough (cache : View) (mode i j : Nat) :=
  let p := o.answer a cache mode i j false
  let q := o.answer a cache mode i j true
  let d := o.denom a false / (T/D)+1
  Nat.ble (o.demand i j*D*S*B*d + (B+penalty)*q*D^3)
    (B*p*D^3 + o.singles a i*o.singles a j*S*B*d)

def prices (cache : View) (mode : Nat) :=
  every a.w fun i ↦ every (i+1) fun j ↦
    Nat.ble (o.score i j).natAbs (32*D) &&
    if i == 0 then o.empty a else o.enough a cache mode i j

def same (cache : View) :=
  every a.w fun i ↦ every (i+1) fun j ↦ [false,true].all fun neg ↦
    let x := o.answer a cache 0 i j neg
    Nat.beq x (o.answer a cache 1 i j neg) && Nat.beq x (o.answer a cache 2 i j neg)

end Offer
end Domino.Matched
