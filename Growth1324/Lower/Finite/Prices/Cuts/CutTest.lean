module

public import Growth1324.Lower.JoiningCell.Integers.Recurrence

/-! # Integer checker for packed cuts

The entire dependency chain here uses only Init. The checker reads
strictly smaller profiles, handles both self interactions before
loading their entries and checks the radix for each packed contraction.
-/
@[expose] public section
namespace Domino.Checker

def Packed.digit (B k x : Nat) := x / B^k % B

namespace Direct.Convolution

/-- Packed lower and upper endpoints, with a bound for the sum of the digits. -/
structure Block where
  lo : Nat
  hi : Nat
  mass : Nat

/-- Load exactly the first n operands, placing the ith one at exponent p i. -/
def load (B : Nat) (p : Nat → Nat) (f : Nat → Option Box) : Nat → Option Block
  | 0 => some ⟨0, 0, 0⟩
  | n+1 => do
    let t ← load B p f n
    let x ← f n
    return ⟨t.lo + x.lo * B ^ p n, t.hi + x.hi * B ^ p n, t.mass + x.hi⟩

/-- Only the selected convolution coefficient is used. -/
def contract (B k : Nat) (x y : Block) : Option Box :=
  if x.mass * y.mass < B then
    some ⟨Packed.digit B k (x.lo*y.lo), Packed.digit B k (x.hi*y.hi)⟩
  else none

/-- Increment vector for a right suffix. The v=0 self term is absent. -/
def increments (B : Nat) (db : Cache) (a r : Code) (first : Bool) :=
  load B (fun i ↦ i) (fun i ↦
    if first && i == a.length then some ⟨0,0⟩
    else (read db (a.take i) r).map Entry.last) (a.length+1)

/-- Total vector for a left child interval. Omit the whole-profile self term. -/
def totals (B : Nat) (db : Cache) (a l : Code) (last : Bool) :=
  let z := a.length - width a a.length
  load B (fun i ↦ a.length+1-i) (fun i ↦
    if z == 0 && i == 0 && last then some ⟨0,0⟩
    else (read db (part a (max i z) a.length) l).map Entry.total) (a.length+1)

/-- The right and left keys for an interior cut, in traversal order. -/
def keys (b : Code) (v : Nat) := (part b v b.length, part b (v-width b v) v)

/-- The shared arithmetic for one cut. -/
def cut (B : Nat) (db : Cache) (a : Code) (k : Code × Code)
    (first last : Bool) : Option Box := do
  let x ← increments B db a k.1 first
  let y ← totals B db a k.2 last
  contract B (a.length+1) x y

/-- Sum the first `n` cuts with multiplicities. `build` supplies `n = b.length + 1`. -/
def across (B : Nat) (db : Cache) (a b : Code) : Nat → Option Box
  | 0 => some ⟨0,0⟩
  | v+1 => do
    let t ← across B db a b v
    let u ← cut B db a (keys b v) (v == 0) (v == b.length)
    return t.add u

/-- Reconstruct both endpoints using the same divisors as the scalar checker. -/
def build (B : Nat) (h : Params) (db : Cache) (a b : Code) : Option Entry := do
  let full := width a a.length == a.length
  let x ← read db (a.take (a.length-1)) b
  let t ← across B db a b (b.length+1)
  let u := if full then t.add (x.total.mul h.root) else t
  let e := u.quot (h.den full)
  return ⟨x.total.add e,e⟩

/-- Filter to strictly smaller dependencies. No trust in table ordering or uniqueness. -/
def below (db : Cache) (n : Nat) : Cache := fun x y ↦
  if x.length+y.length < n then db x y else none

/-- Compare a proposed row with the recovered intervals. -/
def verify (B : Nat) (h : Params) (db : Cache) (band : Band) : Bool :=
  band.2.all fun (b,e) ↦
    match build B h (below db (band.1.length+b.length)) band.1 b with
    | none => false
    | some u =>
      u.total.lo == e.total.lo && u.total.hi == e.total.hi &&
      u.last.lo == e.last.lo && u.last.hi == e.last.hi

end Direct.Convolution
end Domino.Checker
