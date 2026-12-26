module

public import Growth1324.Lower.Analytic.Turn.Time.CutTime

/-! # Six-coordinate enclosures with a complete start and restoration rule -/
@[expose] public section
namespace Domino.Motif.Eight.BlockDiv
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

open Spatial WideTime

abbrev Grid := WideTime.Cell

/-- One grid cell for every component used by the block feedback. -/
structure Row where
  empty : Grid
  single : Grid
  val : Grid
  l : Grid
  tree : Grid
  ll : Grid
  deriving DecidableEq

structure Covers (a : Row) (f : Six) : Prop where
  empty : Bound a.empty f.empty
  single : Bound a.single f.single
  val : Bound a.val f.val
  l : Bound a.l f.l
  tree : Bound a.tree f.tree
  ll : Bound a.ll f.ll

def Row.plus (a b : Row) : Row :=
  ⟨a.empty+b.empty, a.single+b.single, a.val+b.val, a.l+b.l, a.tree+b.tree, a.ll+b.ll⟩

def Row.scale (c : Grid) (a : Row) : Row :=
  ⟨c*a.empty, c*a.single, c*a.val, c*a.l, c*a.tree, c*a.ll⟩

def Row.start (c t : Grid) (a : Row) : Row :=
  ⟨c+t*a.empty, t*a.single, c+t*a.val, t*a.l, t*a.tree, t*a.ll⟩

def Row.cat (a b : Row) : Row :=
  ⟨a.empty*b.empty, a.empty*b.single+a.single*b.empty, a.val*b.val,
   a.l*b.empty+a.val*b.l, a.tree*b.empty+a.val*b.tree,
   a.ll*b.empty+a.l*b.single+a.val*b.ll⟩

def Row.restore (v : Grid) (a : Row) : Row :=
  let t := tBox.v
  let l := a.l+t*v
  ⟨a.empty, a.single+t*a.empty, v, l, a.tree+t*yB.v*l, a.ll+t*l⟩

def unitRow : Row := ⟨.one, .zero, .one, .zero, .zero, .zero⟩

theorem unitCover : Covers unitRow unitSix := by
  exact ⟨oneBound, zeroBound, oneBound, zeroBound, zeroBound, zeroBound⟩

variable {a b : Row} {f g : Six} {c d : Grid} {r t : ℝ}

theorem Covers.plus (u : Covers a f) (v : Covers b g) : Covers (a.plus b) (f.plus g) := by
  exact ⟨u.empty.add v.empty, u.single.add v.single, u.val.add v.val,
    u.l.add v.l, u.tree.add v.tree, u.ll.add v.ll⟩

theorem Covers.scale (u : Covers a f) (w : Bound c r) : Covers (a.scale c) (f.scale r) := by
  exact ⟨w.mul u.empty, w.mul u.single, w.mul u.val, w.mul u.l, w.mul u.tree, w.mul u.ll⟩

theorem Covers.start (u : Covers a f) (w : Bound c r) (z : Bound d t) :
    Covers (a.start c d) (f.withStart r t) := by
  exact ⟨w.add (z.mul u.empty), z.mul u.single, w.add (z.mul u.val),
    z.mul u.l, z.mul u.tree, z.mul u.ll⟩

theorem Covers.cat (u : Covers a f) (v : Covers b g) : Covers (a.cat b) (f.cat g) := by
  exact ⟨u.empty.mul v.empty, (u.empty.mul v.single).add (u.single.mul v.empty),
    u.val.mul v.val, (u.l.mul v.empty).add (u.val.mul v.l),
    (u.tree.mul v.empty).add (u.val.mul v.tree),
    ((u.ll.mul v.empty).add (u.l.mul v.single)).add (u.val.mul v.ll)⟩

theorem Covers.restore (u : Covers a f) (w : Bound c r) (z : Bound tBox.v t) :
    Covers (a.restore c) (restore t r f) := by
  have l := u.l.add (z.mul w)
  exact ⟨u.empty, u.single.add (z.mul u.empty), w, l,
    u.tree.add ((z.mul (yC (x := wideLo)).val).mul l), u.ll.add (z.mul l)⟩

end Domino.Motif.Eight.BlockDiv
