module

public import Growth1324.Lower.Analytic.Turn.Leaf.SharedLeaf

/-! # Time and marker factors for the divided top -/
@[expose] public section
namespace Domino.Motif.Eight.LeafTop
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

structure Rates (p : ℕ) where
  y : Compact.Cell p
  ell : Compact.Cell p
  m : Compact.Cell p
  u : J p
  w : J p
  deriving DecidableEq

variable {p : ℕ} {x : Point} {r : Site p}

def rates (r : Site p) : Rates p :=
  let X := wt p 7265
  let j := wt p (-2104)
  let a := wt p 2490
  let e := wt p (-1581)
  let i := wt p 1805
  let o := wt p 1063
  let y := X+j+a
  let c := X+e+i
  let d := X+j+o
  ⟨y, Compact.Cell.one+j/X, a+e*y/X,
    r.time*(flat i+r.marker*flat (i+wt p (-794)*c/X)),
    r.time*(flat o+r.marker*flat (o+wt p (-726)*d/X))⟩

structure RateFacts (x : Point) (a : Rates p) : Prop where
  y : Bound a.y chosen.y
  ell : Bound a.ell chosen.ell
  m : Bound a.m chosen.m
  u : Spatial.Tracks x a.u (fun q ↦ Short.dTree (S q) (T q))
  w : Spatial.Tracks x a.w (fun q ↦ Short.dPair (S q) (T q))

theorem weightPos (p : ℕ) : 0 < (wt p 7265).lo := by
  change (0 : ℤ) < 7265 * 10^(p-4)
  positivity

theorem ratesSound (hr : Fits r x) : RateFacts x (rates r) := by
  have s := Spatial.marker hr.s
  have t := hr.clock.lift
  have X := (xTracks (x := x) hr.digits).val
  have j := (jTracks (x := x) hr.digits).val
  have a := (aTracks (x := x) hr.digits).val
  have e := (eTracks (x := x) hr.digits).val
  have h := (hTracks (x := x) hr.digits).val
  have b := (bTracks (x := x) hr.digits).val
  have i := (iTracks (x := x) hr.digits).val
  have o := (oTracks (x := x) hr.digits).val
  have y := (X.add j).add a
  have c := (X.add e).add i
  have d := (X.add j).add o
  have pos := weightPos p
  exact ⟨y, oneBound.add (j.div X pos), a.add ((e.mul y).div X pos),
    t.mul ((Spatial.fixed i).add (s.mul (Spatial.fixed (i.add ((h.mul c).div X pos))))),
    t.mul ((Spatial.fixed o).add (s.mul (Spatial.fixed (o.add ((b.mul d).div X pos)))))⟩

end Domino.Motif.Eight.LeafTop
