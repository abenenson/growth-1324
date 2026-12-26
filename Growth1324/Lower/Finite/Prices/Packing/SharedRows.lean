module

public import Growth1324.Lower.Finite.Prices.Cuts.SharedCuts

/-! # Sharing packed operands across rows

Use the shorter row only after comparing every address in the
prefix. A dangling row can have repeated addresses. It can fall
back to the ordinary vector without changing the result.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart.Grid

variable (g : Grid)

def route (back : Bool) (i : Nat) := if back then (g.row i).y else (g.row i).x

def operand (back : Bool) (i j k : Nat) :=
  let e := g.get (g.route back i k) j
  if back then e.total else e.last

def aligned (back : Bool) (i p k : Nat) :=
  every k fun u ↦ Nat.beq (g.route back i u) (g.route back p u)

def borrow (back : Bool) (i j k : Nat) (supply : Nat → Nat → Box) :=
  let p := g.route back i (k-1)
  if g.aligned back i p k then atNat p fun u ↦ supply u j
  else vector (g.operand back i j) k

def bank (back : Bool) : Nat → Nat → Nat → Box
  | 0, _, _ => ⟨0,0⟩
  | k+1, i, j =>
    let p := g.borrow back i j k (bank back k)
    let a := g.operand back i j k
    let d := base^k
    ⟨Nat.add p.lo (Nat.mul a.lo d), Nat.add p.hi (Nat.mul a.hi d)⟩

def useBank (back mask : Bool) (m i j : Nat) :=
  if mask then g.borrow back i j m (g.bank back m)
  else g.bank back (m+1) i j

def cachedCut (i j v : Nat) :=
  let p := (g.row i).key
  let m := p.length
  let b := g.col j
  let x := atNat (b.x v) fun r ↦ g.useBank false (v == 0) m i r
  let y := atNat (b.y v) fun l ↦
    g.useBank true (width p m == m && v == b.key.length) m i l
  x.mul y

def sweep (f : Nat → Box) : Nat → Box
  | 0 => ⟨0,0⟩
  | k+1 => (sweep f k).add (f k)

def finish (h : Params) (i j : Nat) (s : Box) :=
  let a := g.row i
  let m := a.key.length
  let full := width a.key m == m
  let x := (g.get (a.x (m-1)) j).total
  let z : Box := ⟨Packed.digit base m s.lo, Packed.digit base m s.hi⟩
  let u := if full then z.add (x.mul h.root) else z
  let e := u.quot (h.den full)
  (⟨x.add e,e⟩ : Entry)

def cachedCell (h : Params) (i j : Nat) :=
  let t := g.data i j
  let s := sweep (g.cachedCut i j) ((g.col j).key.length+1)
  fits t && agrees t (g.finish h i j s)

def checkWith (h : Params) (check : Nat → Nat → Bool) :=
  g.layout && fits (g.data 0 0) && agrees (g.data 0 0) ⟨h.root,h.root⟩ &&
    every (g.height-1) fun i ↦ every g.breadth fun j ↦
      atNat (i+1) fun a ↦ atNat j fun b ↦ check a b

def cached (h : Params) := g.checkWith h (g.cachedCell h)

end Domino.Checker.Direct.Chart.Grid
