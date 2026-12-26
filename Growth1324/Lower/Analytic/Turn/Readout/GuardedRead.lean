module

public import Growth1324.Lower.Analytic.Turn.Readout.EndpointSlopes
public import Growth1324.Lower.Analytic.Turn.Sources.CornerInputs

/-! # Guarded stationary readout from a spatial jet -/
@[expose] public section
namespace Domino.Motif.Eight.Readout
open Station Spatial
set_option maxHeartbeats 500000

variable {p : ℕ} {x : Point} {r : SourceBox.Site p} {k : Spatial.Jet p} {d : Spatial.Output p}

/-- Check every cell, including the value absent from the four readout formulas. -/
def validJet (u : Spatial.Jet p) : Bool :=
  EndpointDet.valid u.v && EndpointDet.valid u.s && EndpointDet.valid u.z &&
  EndpointDet.valid u.ss && EndpointDet.valid u.sz && EndpointDet.valid u.zz

def result (a : SourceBox.Site p) (u : Spatial.Jet p) : Spatial.Output p :=
  Spatial.read a.s a.t (SourceBox.wt p 7265) u

def accepts (a : SourceBox.Site p) (u : Spatial.Jet p) (b : Spatial.Output p) : Bool :=
  EndpointDet.valid a.s && EndpointDet.valid a.t && EndpointDet.valid (SourceBox.wt p 7265) &&
  validJet u && EndpointDet.refines (result a u) b

theorem refinement (ok : accepts r k d = true) :
    EndpointDet.refines (result r k) d = true := by
  exact (Bool.and_eq_true_iff.mp ok).2

/-- Numerical acceptance and actual jet semantics are separate obligations. -/
theorem enclose (fit : SourceBox.Fits r x) (ok : accepts r k d = true)
    (h : Spatial.Tracks x k Short.explicitK) : Spatial.Encloses x d := by
  have ha : Spatial.Bound (SourceBox.wt p 7265) chosen.x :=
    (SourceBox.xTracks (x := x) fit.digits).val
  exact EndpointDet.transport (Spatial.outputs fit.region fit.s fit.t ha h) (refinement ok)

end Domino.Motif.Eight.Readout
