module

public import Growth1324.Lower.Finite.Sites.Replay.FourStepWords

/-! # A bounded replay over the frozen dependency closure

Rows are in strictly increasing source order. Each previous trace
is local to one mode. A whole root can reuse a terminal numerator
but the hidden denominator and floor still come from its own row.
-/
@[expose] public section
namespace Domino.D4Replay
open D4Pack

abbrev Input := Nat → Nat
abbrev Rows := Nat → Nat → Nat

def get (x bits i : Nat) := Nat.mod (Nat.shiftRight x (bits*i)) (2^bits)
def word (x i : Nat) := get x 64 i
def field (p : Input) (i t : Nat) := p (64+13*i+t)
def atGap (x : Rows) (i j : Nat) := get (x i 1) 8 j
def col (x : Rows) (i m d : Nat) := word (x i 6) (2*d+m)
def floor (x : Rows) (i d : Nat) := load (x i (7+d))

def width (p : Input) (i j : Nat) :=
  if j == 0 then 0 else get (field p i 1) 5 (j-1)

def factor (w start len : Nat) :=
  (List.range len).foldl (fun s k ↦ s + min (k+1) (get w 5 (start+k))*2^(5*k))
    (31*2^(5*len))

/-- Check both the prefix key and every retained pointer. The reused
trace includes gap zero, so only keep - 1 widths are shared. -/
def reuse (p : Input) (x : Rows) (i : Nat) :=
  let a := x i 2
  let n := x i 3
  if n == 0 then a == 0 else
    0 < a && a < i && n ≤ x i 0 && n ≤ x a 0 &&
    get (field p i 1) (5*(n-1)) 0 == get (field p a 1) (5*(n-1)) 0 &&
    get (x i 1) (8*n) 0 == get (x a 1) (8*n) 0

def route (p : Input) (x : Rows) (i : Nat) :=
  let n := x i 0
  let w := field p i 1
  let a := field p i 2
  n ≤ 12 && x i 1 < 2^(8*n) && reuse p x i &&
  (if i == 0 then n == 0 && a == 0 && w == 31 else
    0 < n && width p i n == n && w == factor w 0 n &&
    a < i && x a 0 + 1 == n && field p a 1 == factor w 1 (n-1) &&
    field p (i-1) 0 < field p i 0 &&
    (List.range i).all (fun h ↦ field p h 1 != w) &&
    (List.range n).all fun j ↦
      let k := atGap x i j
      let b := width p i j
      k < i && b ≤ j && x k 0 == b && field p k 1 == factor w (j-b) b)

def envelope (p : Input) (x : Rows) (i : Nat) :=
  let a := field p i 2
  let high := field p i 6
  let cap := x i 4
  field p i 3 < 2^47 && valid (load (field p i 4)) &&
  high < 2^320 && cap < 2^320 && x i 5 < 2^640 && x i 6 < 2^640 &&
  field p i 5 < 2^320 &&
  (List.range 5).all fun d ↦
    let r := word high d
    let c := word cap d
    let h := floor x i d
    let u := floor x a d
    valid h && valid u && ge h u &&
    word (field p i 5) d == col x i 0 d &&
    p 1 ≤ r && r < 2^44 && r ≤ word (field p a 6) d &&
    p 1 ≤ c && c < 2^44 && c ≤ word (x a 4) d &&
    (i != 0 || d < 2 || c ≤ word cap (d-1)) &&
    (field p i (8+d) == 0 || field p i (8+d) == x i (7+d)) &&
    (i != 0 || p (15+d) == x i (7+d)) &&
    (i != 22 || p (9+d) == x i (7+d) && p (38+d) == x a (7+d))

/-- Reject unused high words before extracting the six prefix bills,
the selected marked values and the packed path. -/
def narrow (p : Input) :=
  p 35 < 2^120 && [25,26,27,31,354].all (fun j ↦ p j < 2^5120) &&
    (List.range 6).all fun k ↦ p (366+5*k) < 2^5120 && p (367+5*k) < 2^5120

def bound (p : Input) (x : Rows) :=
  let a := load (p 2)
  narrow p && S < p 0 && p 0 < p 1 && p 1 < 2^44 && valid a && ge a (rep (p 1)) &&
  p 396 == 23 && p 22 == 22 && field p 0 0 == 0 &&
  p 14 == field p 0 6 && p 20 == x 0 4 &&
  p 5 == x 22 4 && p 6 == field p 22 6 && p 7 == x 22 5 && p 8 == x 22 6 &&
  p 3 == x 22 12 && p 4 == x 22 13 &&
  p 36 == x (field p 22 2) 4 && p 37 == field p (field p 22 2) 6 &&
  (List.range 23).all fun i ↦ route p x i && envelope p x i

def next (p : Input) (h : Nat) :=
  checked (Nat.add (load (p 2)) (scale h (p 0) S))

def zero (p : Input) (x : Rows) (d : Nat) :=
  let fixed := scale (Nat.sub (load (p 2)) (rep (p 1))) S (p 1-p 0)
  (List.range (5-d)).foldl (fun z k ↦ minimum z (floor x 0 (d+k))) (minimum unit fixed)

/-- Division-free scalar test. Every rounded quotient must be at least `r`. If `r` is below the proposal,
some site must also have rounded quotient `r`. -/
def cross (y f r proposal : Nat) :=
  let get := fun x i ↦ Nat.mod (Nat.shiftRight x (192*i)) (2^52)
  let result := (List.range 80).foldl (fun a i ↦
    let num := Nat.mul (get y i) S
    let den := Nat.add S (get f i)
    (a.1 && Nat.ble (Nat.mul den r) num, a.2 || Nat.blt num (Nat.mul den (r+1))))
    (true,r == proposal)
  valid y && valid f && Nat.blt 0 r && Nat.ble r proposal &&
    Nat.blt proposal (2^44) && result.1 && result.2

inductive Guard where
  | divide
  | multiply
  | packed

/-- Cap and upper checks are scalar. Only the minimum over sites
changes between the three payment implementations. -/
def payments (p : Input) (method : Guard) (i m cap upper trial fees : Nat)
    (floors : Nat → Nat) (y : Nat) :=
  let check := match method with
    | .divide => scalar
    | .multiply => cross
    | .packed => win
  ((List.range 5).foldl (fun state d ↦
    let r := word fees (2*d+m)
    let accept := p 1 ≤ r && r ≤ word cap d && r ≤ word upper d &&
      (i != 0 || r == p 1) &&
      check state.1 (floors d) r (word trial (5*m+d))
    (next p (residual state.1 r 0),state.2 && accept)) (y,true)).2

def one (p : Input) (method : Guard) :=
  [0,1].all fun m ↦ payments p method 22 m (p 5) (p 6) (p 7) (p 8)
    (fun d ↦ load (p (9+d))) (load (p (3+m)))

def promote (p : Input) :=
  (List.range 5).all fun d ↦
    let v := load (p (9+d))
    let u := load (p (38+d))
    word (p 5) d ≤ word (p 36) d && word (p 6) d ≤ word (p 37) d &&
      valid v && valid u && ge v u

structure Gap where
  start : Nat
  depth : Nat
  masked : Bool
  rate : Nat
  h : Nat
  deriving Inhabited

structure Result where
  past : List Gap
  y : Nat
  exactH : Nat
  deriving Inhabited

abbrev Book := List (Result × Result)

def prior (b : Book) (i k : Nat) (mode : Bool) :=
  let s := b.getD (i-1-k) default
  if mode then s.2 else s.1

structure Policy where
  share : Bool := true
  alias : Bool := true
  method : Guard := .packed
  anchors : Bool := true

def initial (p : Input) (x : Rows) (mode : Bool) : Gap :=
  let z := zero p x 1
  ⟨0,0,mode,0,if mode then minimum z (floor x 0 0) else z⟩

def empty (p : Input) (x : Rows) (mode anchors : Bool) (s : Gap) : Gap :=
  let j := s.depth+1
  let d := if s.start == 0 && !mode then j+1 else j
  let r := if 4 < d then p 1 else
    if s.start == 0 then word (p 20) d
    else word (field p s.start (if s.masked then 6 else 5)) d
  let z := zero p x (min d 4)
  let h := if anchors && s.masked && s.start != 0 && d ≤ 4 then
      maximum z (floor x s.start d) else z
  ⟨s.start,j,s.masked,r,residual (next p s.h) r h⟩

/-- When `i = k`, including the first step, the carry is zero without reading a rate. Otherwise it uses `s.rate`. -/
def accumulate (p : Input) (k n : Nat) (past : List Gap) :=
  let row := (past.take n).reverse
  let out := row.foldl (fun a s ↦
    let i := a.1
    let u := field p i 2
    let q := Nat.add (field p i 3) (if u == 0 then p 0 else 0)
    let carry := if i == k then 0 else scale a.2 S s.rate
    let inc := load (field p i 4)
    (u,checked (Nat.add carry (Nat.add inc (scale s.h q S))))) (k,0)
  if row.length == n && out.1 == 0 then checked (Nat.add out.2 (load (p 2))) else bad

def advance (p : Input) (x : Rows) (policy : Policy) (b : Book) (i : Nat)
    (mode : Bool) (past : List Gap) (j : Nat) :=
  let k := atGap x i j
  if j == 0 then [initial p x mode]
  else if k == 0 then empty p x mode policy.anchors (past.headD default) :: past
  else
    let n := x k 0
    let masked := mode && n == j
    let y := if policy.alias && n == j then (prior b i k mode).y else accumulate p k n past
    let r := word (field p k (if masked then 6 else 5)) 0
    let a := if masked then (if policy.anchors then floor x k 0 else 0)
      else (prior b i k false).exactH
    ⟨k,0,masked,r,residual y r a⟩ :: past

def compute (p : Input) (x : Rows) (policy : Policy) (b : Book) (i : Nat) (mode : Bool) :
    Result :=
  let keep := if policy.share then x i 3 else 0
  let src := x i 2
  let prev := if keep == 0 then [] else (prior b i src mode).past.drop (x src 0 - keep)
  let past := (List.range (x i 0-keep)).foldl
    (fun a k ↦ advance p x policy b i mode a (keep+k)) prev
  let y := accumulate p i (x i 0) past
  ⟨past,y,residual y (col x i 0 0) 0⟩

def row (p : Input) (x : Rows) (policy : Policy) (i m : Nat) (out : Result) :=
  out.past.length == x i 0 && out.past.all (fun h ↦ valid h.h) &&
  out.y == load (x i (12+m)) &&
  (m != 0 || field p i 7 == 0 || out.exactH == load (field p i 7)) &&
  payments p policy.method i m (x i 4) (field p i 6) (x i 5) (x i 6) (floor x i) out.y

def replay (p : Input) (x : Rows) (policy : Policy) :=
  ((List.range 23).foldl (fun acc i ↦
    let a := compute p x policy acc.1 i false
    let b := compute p x policy acc.1 i true
    ((a,b)::acc.1,acc.2 && row p x policy i 0 a && row p x policy i 1 b))
    ([],true)).2

def verify (p : Input) (x : Rows) (policy : Policy) :=
  bound p x && replay p x policy

end Domino.D4Replay
