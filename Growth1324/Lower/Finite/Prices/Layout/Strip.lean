module

public import Growth1324.Lower.Finite.Prices.Packing.SharedRows

/-! # Bounded checks for slices of the rectangular chart

The value in row zero comes from column zero. A slice of the other
rows can use any column of its source rows. The driver
can divide that slice into shorter ranges of output columns.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart.Grid

/-- Test half-open intervals in both coordinates on the cached reader. -/
def tile (g : Grid) (h : Params) (a b c d : Nat) :=
  every (b-a) fun i ↦ every (d-c) fun j ↦
    atNat (a+i) fun x ↦ atNat (c+j) fun y ↦ g.cachedCell h x y

/-- The strip contains the row, all its prefixes, and all clipped suffixes. -/
def sources (g : Grid) (keep : Nat → Bool) (a b : Nat) :=
  every (b-a) fun u ↦
    let i := a+u
    let edge := g.row i
    keep i && every (edge.key.length+1) fun k ↦ keep (edge.x k) && keep (edge.y k)

/-- Keep column zero even outside the strip to supply all aliases. -/
def strip (g : Grid) (keep : Nat → Bool) : Grid :=
  { g with data := fun i j ↦
      if j == 0 || keep i then g.data i j else ⟨⟨0,0⟩,⟨0,0⟩⟩ }

/-- The layout and root can be checked once before joining disjoint tiles. -/
def header (g : Grid) (h : Params) :=
  g.layout && fits (g.data 0 0) && agrees (g.data 0 0) ⟨h.root,h.root⟩

end Domino.Checker.Direct.Chart.Grid
