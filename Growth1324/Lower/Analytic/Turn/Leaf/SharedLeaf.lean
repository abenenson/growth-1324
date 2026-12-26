module

public import Growth1324.Lower.Analytic.Turn.Sources.SingletonSolve
public import Growth1324.Lower.Analytic.Turn.Readout.CornerBounds

/-! # The free quotient and shared leaf at a spatial point -/
@[expose] public section
namespace Domino.Motif.Eight.LeafTop
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

/-- The four inputs upstream of the leaf and top. -/
structure Prior (p : ℕ) where
  value : J p
  last : J p
  tree : J p
  pair : J p

structure Base (p : ℕ) where
  cross : J p
  freeQ : J p
  leaf : J p
  deriving DecidableEq

variable {p : ℕ} {x : Point} {r : Site p} {d : Solve p} {v : Prior p}

noncomputable section
def atCuts (g : ℝ → ℝ → ℝ → ℝ → ℝ) (x : Point) :=
  g (T x) (Y x) (pureValue (S x) (T x)) (Short.redCut (S x) (T x))

structure PriorFacts (x : Point) (v : Prior p) : Prop where
  value : Spatial.Tracks x v.value (atCuts Short.value)
  last : Spatial.Tracks x v.last (atCuts Short.last)
  tree : Spatial.Tracks x v.tree (atCuts Short.tree)
  pair : Spatial.Tracks x v.pair (atCuts Short.pair)

structure BaseFacts (x : Point) (b : Base p) : Prop where
  cross : Spatial.Tracks x b.cross (fun y ↦ T y * Y y)
  freeQ : Spatial.Tracks x b.freeQ (atCuts Short.f)
  leaf : Spatial.Tracks x b.leaf (atCuts Short.ellRow)
end

/-- Divide the cross term first. This leaf is used in both later terms. -/
def base (r : Site p) (d : Solve p) (v : Prior p) : Base p :=
  let t := r.time
  let z := r.free
  let C := t*z
  ⟨C, (one+t*(wtJ p (-2104)*z+v.value))/d.pz, (C/d.dz)*(d.pz+t*t*v.last)⟩

theorem baseSound (hr : Fits r x) (hd : Solved x d) (hv : PriorFacts x v) :
    BaseFacts x (base r d v) := by
  have t := hr.clock.lift
  have z := Spatial.free hr.z
  have C := t.mul z
  have j := jTracks (x := x) hr.digits
  exact ⟨C, (oneTracks.add (t.mul ((j.mul z).add hv.value))).div hd.pz hd.positive.2.1,
    (C.div hd.dz hd.positive.2.2.2.2).mul (hd.pz.add ((t.mul t).mul hv.last))⟩

end Domino.Motif.Eight.LeafTop
