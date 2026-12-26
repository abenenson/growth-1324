module

public import Growth1324.Lower.Finite.Prices.Bounds.PaymentTests

/-! # Share path counts and mixed terms at canonical column keys

The index only suggests a normal form for an argument. The comparison
in `fetch` also permits evaluation on profiles outside the grid.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart

structure Ledger where
  col : Nat → Code
  address : Code → Nat
  db : Cache
  h : Params

namespace Ledger
variable (d : Ledger)

def fetch {α : Type} (f : Code → α) (p : Code) :=
  let i := d.address p
  if d.col i == p then atNat i fun j ↦ f (d.col j) else f p

def paths : Nat → Code → Option Nat
  | 0, p => if p.isEmpty then some unit else none
  | fuel+1, p => do
    let r ← (List.range p.length).foldlM (fun u i ↦ do
      let j := i+1
      let a ← d.fetch (alpha d.h d.db) (part p (j-width p j) j)
      let w ← d.fetch (paths fuel) (part p j p.length)
      return u+a.lo*w) 0
    return unit + r/unit

def line (p : Code) : Option (List (Code × Nat)) :=
  ((List.range (p.length+1)).filter (fun j ↦ width p j == j)).mapM fun j ↦ do
    return (p.take j,← d.fetch (d.paths p.length) (part p (max 1 j) p.length))

def moment (p q : Code) : Option Nat :=
  d.fetch (fun i ↦ d.fetch (mixed d.h d.db i) q) p

def eval (p q : Code) : Option Nat := do
  let a ← d.fetch d.line p
  let b ← d.fetch d.line q
  let r ← b.foldlM (fun s j ↦ do
    let u ← a.foldlM (fun v i ↦ do
      let e ← d.moment i.1 j.1
      return v+i.2*e) 0
    return s+j.2*(u/unit)) 0
  return r/unit/(unit/scale)

def columnOk (ps : List (Code × Mark)) (f : Quote) (a : (Code × Mark) × Nat) :=
  (ps.take (a.2+1)).zipIdx.all fun (q,j) ↦
    d.eval a.1.1 q.1 == some (f a.2 j)

def verify (ps : List (Code × Mark)) (f : Quote) :=
  ps.zipIdx.all (d.columnOk ps f)

def block (ps : List (Code × Mark)) (f : Quote) (start count : Nat) :=
  ((ps.zipIdx.drop start).take count).all (d.columnOk ps f)

end Ledger

end Domino.Checker.Direct.Chart
