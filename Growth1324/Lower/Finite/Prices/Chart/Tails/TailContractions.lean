module

public import Growth1324.Lower.Finite.Prices.Cuts.SharedCuts

/-! # Cell contractions from the tail of a column

Deleting the first node of a column moves each positive cut down by one.
The right address of a cut stays the same. The left address also
stays the same unless the left block starts at the first node.
Thus a cell needs only its cut at zero, the cuts whose left block
reaches the first node, and one product that the shorter column
masks. At those cuts the left total is replaced by its change.

A walk over the tree of tails carries one middle coefficient. The
child lists are untrusted and are checked once for the whole chart.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart

/-- Force both endpoints before they are shared. -/
def hold {α : Type} (b : Box) (f : Box → α) :=
  atNat b.lo fun l ↦ atNat b.hi fun u ↦ f ⟨l,u⟩

namespace Grid
variable (g : Grid)

/-- The left block of this cut starts at the first node. -/
def turn (j v : Nat) := Nat.beq (width (g.col j).key v) v

/-- The change in a total when the first node of the column is deleted. -/
def gain (i l : Nat) : Box :=
  let a := (g.get i l).total
  let b := (g.get i ((g.col l).x 1)).total
  ⟨Nat.sub a.lo b.lo, Nat.sub a.hi b.hi⟩

def gains (i l n : Nat) :=
  vector (fun k ↦ g.gain ((g.row i).y k) l) n

/-- The packed product at cut v+1, with its left total replaced by the change. -/
def fresh (i j v : Nat) :=
  let p := (g.row i).key
  let m := p.length
  let b := g.col j
  let x := atNat (b.x (v+1)) (fun r ↦ g.xs i r (m+1))
  let y := atNat (b.y (v+1)) (fun l ↦ g.gains i l
    (if width p m == m && v+1 == b.key.length then m else m+1))
  x.mul y

/-- The cut at zero and the turns. All other cuts are skipped. -/
def turns (i j : Nat) : Nat → Box
  | 0 => g.cut i j 0
  | v+1 => if g.turn j (v+1) then (turns i j v).add (g.fresh i j v) else turns i j v

/-- The middle coefficient that the ordinary checker extracts from every cut. -/
def coefficient (i j : Nat) : Box :=
  let s := g.combine i j ((g.col j).key.length+1)
  let m := (g.row i).key.length
  ⟨Packed.digit base m s.lo, Packed.digit base m s.hi⟩

/-- The increase of the middle coefficient over the tail of the column. -/
def step (i j : Nat) : Box :=
  let a := g.row i
  let m := a.key.length
  let b := g.col j
  let t := b.x 1
  let s := g.turns i j b.key.length
  let z : Box := ⟨Packed.digit base m s.lo, Packed.digit base m s.hi⟩
  z.add ((g.get (a.x m) t).last.mul (g.get (a.y 0) ((g.col t).y 0)).total)

/-- The remaining arithmetic of a cell, given its middle coefficient. -/
def settle (h : Params) (i j : Nat) (z : Box) :=
  let a := g.row i
  let m := a.key.length
  let full := width a.key m == m
  let x := (g.get (a.x (m-1)) j).total
  let u := if full then z.add (x.mul h.root) else z
  let e := u.quot (h.den full)
  (⟨x.add e,e⟩ : Entry)

/-- Compare the addresses of a nonempty column with those of its tail. -/
def linked (j : Nat) :=
  let b := g.col j
  let t := g.col (b.x 1)
  Nat.beq (t.key.length+1) b.key.length && every b.key.length fun v ↦
    Nat.beq (b.x (v+1)) (t.x v) &&
      (if g.turn j (v+1) then
        !(Nat.beq (b.y (v+1)) 0) && Nat.beq ((g.col (b.y (v+1))).x 1) (t.y v)
      else Nat.beq (b.y (v+1)) (t.y v))

/-- Both endpoints fit, and deleting the first node does not increase the total. -/
def tame (i j : Nat) :=
  let e := g.get i j
  let a := (g.get i ((g.col j).x 1)).total
  fits e && (Nat.beq j 0 || (Nat.ble a.lo e.total.lo && Nat.ble a.hi e.total.hi))

/-- Every nonempty column is listed under its tail, and every listed child is valid. -/
def ready (kids : Nat → List Nat) :=
  every g.height (fun i ↦ every g.breadth fun j ↦ g.tame i j) &&
  every g.breadth fun j ↦
    (Nat.beq j 0 || (g.linked j && (kids ((g.col j).x 1)).any (Nat.beq j))) &&
      (kids j).all fun c ↦
        Nat.blt c g.breadth && !(Nat.beq c 0) && Nat.beq ((g.col c).x 1) j

/-- Check a column and all columns below it with one running coefficient. -/
def walk (h : Params) (kids : Nat → List Nat) (i : Nat) : Nat → Nat → Box → Bool
  | 0, _, _ => false
  | f+1, j, z => agrees (g.data i j) (g.settle h i j z) &&
      (kids j).all fun c ↦ hold (z.add (g.step i c)) (walk h kids i f c)

/-- Columns have length at most eighteen, so nineteen levels suffice. -/
def slim (h : Params) (kids : Nat → List Nat) :=
  g.layout && fits (g.data 0 0) && agrees (g.data 0 0) ⟨h.root,h.root⟩ &&
    every (g.height-1) fun i ↦ atNat (i+1) fun a ↦
      hold (g.coefficient a 0) (g.walk h kids a 19 0)

def factored (h : Params) (kids : Nat → List Nat) := g.ready kids && g.slim h kids

end Grid
end Domino.Checker.Direct.Chart
