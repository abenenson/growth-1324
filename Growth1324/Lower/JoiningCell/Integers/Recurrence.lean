module

public import Growth1324.Lower.JoiningCell.Integers.UnrolledTest

/-! # Direct two-sided integer recurrence for short profiles

Use the full difference recurrence with directed integer division on
both endpoints. The computation fails on missing slices. In a table
entry `last` counts placements ending at the last first-side gap, with `last = total` for an empty first profile.
-/
@[expose] public section
namespace Domino.Checker.Direct

abbrev Code := List Nat

def clip : Code → Nat → Code
  | [], _ => []
  | x::xs, k => min x k :: clip xs (k+1)

def part (p : Code) (l r : Nat) := clip ((p.drop l).take (r-l)) 1

def tail (p : Code) := part p 1 p.length

def width (p : Code) (j : Nat) := if j == 0 then 0 else p[j-1]?.getD 0

structure Box where
  lo : Nat
  hi : Nat

def Box.add (x y : Box) : Box := ⟨x.lo+y.lo,x.hi+y.hi⟩
def Box.mul (x y : Box) : Box := ⟨x.lo*y.lo,x.hi*y.hi⟩
def Box.quot (x y : Box) : Box := ⟨x.lo/y.hi,ceilDiv x.hi y.lo⟩

structure Entry where
  total : Box
  last : Box

structure Params where
  g : Nat
  root : Box

/-- Extra digits keep the elementary two-sided bounds narrow. -/
def unit : Nat := 1000000000000000000000000

def iter (g : Nat) : Nat → Nat
  | 0 => unit
  | k+1 => let r := iter g k; unit+r*r/g

def params (goal : Nat) : Option Params :=
  let g := goal*(unit/100000)
  let r := iter g 48
  let u := r+3
  if r == unit+r*r/g && u*u ≤ g*(u-unit) && u+u < g then some ⟨g,⟨r,u⟩⟩
  else none

def Params.den (h : Params) (full : Bool) : Box :=
  let e := if full then h.root.add h.root else h.root
  ⟨h.g-e.hi,h.g-e.lo⟩

abbrev Cache := Code → Code → Option Entry

def start (h : Params) : Cache := fun a b ↦
  if a.isEmpty && b.isEmpty then some ⟨h.root,h.root⟩ else none

def read (db : Cache) (a b : Code) : Option Entry := do
  if a.isEmpty then
    let x ← db b []
    return ⟨x.total,x.total⟩
  db a b

/-- Omit the two self-interactions. The full-profile one also supplies
the extra product of the previous prefix and the zero-zero count. -/
def term (db : Cache) (a b : Code) (i v : Nat) : Option Box := do
  let m := a.length
  let n := b.length
  let z := m-width a m
  if (i == m && v == 0) || (z == 0 && i == 0 && v == n) then return ⟨0,0⟩
  let x ← read db (a.take i) (part b v n)
  let y ← read db (part a (max i z) m) (part b (v-width b v) v)
  return x.last.mul y.total

def foldBox (k : Nat) (f : Nat → Option Box) :=
  (List.range k).foldlM (fun u i ↦ do return Box.add u (← f i)) (⟨0,0⟩ : Box)

def build (h : Params) (db : Cache) (a b : Code) : Option Entry := do
  let m := a.length
  let full := width a m == m
  let x ← read db (a.take (m-1)) b
  let t ← foldBox (m+1) fun i ↦ foldBox (b.length+1) (term db a b i)
  let u := if full then t.add (x.total.mul h.root) else t
  let e := u.quot (h.den full)
  return ⟨x.total.add e,e⟩

abbrev Band := Code × List (Code × Entry)

def lookup (h : Params) (rs : List Band) : Cache := fun p q ↦ do
  if p.isEmpty then return ← start h p q
  let band ← rs.find? (fun b ↦ b.1 == p)
  let e ← band.2.find? (fun e ↦ e.1 == q)
  return e.2

/-- Check a proposed band using only strictly smaller total lengths. -/
def verify (h : Params) (db : Cache) (band : Band) : Bool :=
  band.2.all fun (q,e) ↦
    let a := band.1
    let sub : Cache := fun x y ↦
      if x.length+y.length < a.length+q.length then db x y else none
    match build h sub a q with
    | none => false
    | some u =>
      u.total.lo == e.total.lo && u.total.hi == e.total.hi &&
      u.last.lo == e.last.lo && u.last.hi == e.last.hi

def alpha (h : Params) (db : Cache) (a : Code) : Option Box := do
  let x ← read db a []
  return (x.total.mul ⟨unit,unit⟩).quot (h.den false)

def ways (h : Params) (db : Cache) : Nat → Code → Option Nat
  | 0, p => if p.isEmpty then some unit else none
  | fuel+1, p => do
    let r ← (List.range p.length).foldlM (fun u i ↦ do
      let j := i+1
      let a ← alpha h db (part p (j-width p j) j)
      let w ← ways h db fuel (part p j p.length)
      return u+a.lo*w) 0
    return unit + r/unit

/-- A sparse endpoint row indexed by complete root boundaries. -/
def row (h : Params) (db : Cache) (p : Code) : Option (List (Code × Nat)) :=
  ((List.range (p.length+1)).filter (fun j ↦ width p j == j)).mapM fun j ↦ do
    return (p.take j,← ways h db p.length (part p (max 1 j) p.length))

def delta (h : Params) (db : Cache) (p : Code) : Option Nat := do
  let a ← alpha h db p
  if p.isEmpty then return a.lo
  return a.lo - (← alpha h db (tail p)).hi

def mixed (h : Params) (db : Cache) (p q : Code) : Option Nat := do
  let x ← read db p q
  let y ← if p.isEmpty then pure 0 else do pure (← read db (tail p) q).total.hi
  let z ← if q.isEmpty then pure 0 else do pure (← read db p (tail q)).total.hi
  let t ← if p.isEmpty || q.isEmpty then pure 0 else do
    pure (← read db (tail p) (tail q)).total.lo
  let l ← delta h db p
  let r ← delta h db q
  return (x.total.lo+t-y-z)*unit/(h.den false).hi + l*r/unit

def lhs (h : Params) (db : Cache) (p q : Code) : Option Nat := do
  let a ← row h db p
  let b ← row h db q
  let r ← b.foldlM (fun s j ↦ do
    let u ← a.foldlM (fun v i ↦ do
      let e ← mixed h db i.1 j.1
      return v+i.2*e) 0
    return s+j.2*(u/unit)) 0
  return r/unit/(unit/scale)

def test (h : Params) (db : Cache) (p q : Code × Mark) : Bool :=
  match lhs h db p.1 q.1 with
  | none => false
  | some v => fastPair p.2 q.2 v

end Domino.Checker.Direct
