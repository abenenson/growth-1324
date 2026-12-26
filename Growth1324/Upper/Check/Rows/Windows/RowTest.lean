import Growth1324.Upper.Check.Rows.Windows.ChunkSets
import Growth1324.Upper.Check.Rows.Windows.TierTables
import Growth1324.Upper.Check.Rows.Windows.NaturalSums

/-! What a window tests for each of its rows. Definitions only. `RowFacts` says what an accepted row proves.

`rowTest` asks first that every record read by the arithmetic has its index within its file and its chunk in the window's list. Only then does
it run the shorter first half `light`, the second half and the law of the two indexes. -/
namespace Growth1324.Upper.Check.Rows.Windows
open Decode WindowLight

noncomputable section
/-- The second half of the row test in tier `t`, with the shared tables. -/
def secondIn (G : Files) (t : Bool) (b : Nat) : Bool :=
  RowLeaf.leaf (sizeOf t) (lanesOf t) (RowLeaf.rowOf (tierWith t (tables t)) (rowsOf G) b)

/-- The index law of row `b`, after the chunks that it reads. -/
def lawIn (G : Files) (ks : Nat → List Nat) (b : Nat) : Bool :=
  and (and (has G ks 0 b) (and (and (has G ks 2 b) (has G ks 2 (Nat.succ b)))
    (and (has G ks 4 b) (has G ks 4 (Nat.succ b))))) (law G b)

/-- All tests of row `b` in tier `t`: listed chunks, `served`, `light`, second half, index law. -/
def tierTest (G : Files) (ks : Nat → List Nat) (t : Bool) (b : Nat) : Bool :=
  and (and (covers G ks b) (served G b))
    (and (quickRow G t (tables t) (heights t) (heightZero t) b)
      (and (secondIn G t b) (lawIn G ks b)))

/-- All tests of row `b`, in the tier that its stored header names. -/
def rowTest (G : Files) (ks : Nat → List Nat) (b : Nat) : Bool :=
  cond (tierE (edge G b)) (tierTest G ks true b) (tierTest G ks false b)
end
end Growth1324.Upper.Check.Rows.Windows
