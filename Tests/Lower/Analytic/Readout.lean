module

public import Growth1324.Lower.Analytic.Turn.Readout.CornerBounds

/-! # Rejection tests for the stationary readout -/
@[expose] public section
namespace Domino.Motif.Eight.Readout
open Station Spatial
set_option maxHeartbeats 500000

variable {p : ℕ}

def flipFirst (k : Spatial.Jet p) : Spatial.Jet p :=
  {k with s := k.z, z := k.s}

def flipSecond (k : Spatial.Jet p) : Spatial.Jet p :=
  {k with sz := k.zz, zz := k.sz}

def invalidValue (k : Spatial.Jet p) : Spatial.Jet p :=
  {k with v := {k.v with ok := false}}

def invalidMixed (k : Spatial.Jet p) : Spatial.Jet p :=
  {k with sz := {k.sz with ok := false}}

def adverse (k : Spatial.Jet p) : Spatial.Jet p :=
  {k with z := {k.z with hi := k.z.hi + 1}}

theorem wrongOrder :
    accepts SourceBox.row12 (flipFirst jet12) EndpointDet.row12 = false ∧
    accepts SourceBox.row31 (flipFirst jet31) EndpointDet.row31 = false ∧
    accepts SourceBox.row12 (flipSecond jet12) EndpointDet.row12 = false ∧
    accepts SourceBox.row31 (flipSecond jet31) EndpointDet.row31 = false := by
  decide +kernel

/-- The value bit is invisible to read, so refinement alone would miss its failure. -/
theorem invalidPrimal :
    EndpointDet.refines (result SourceBox.row12 (invalidValue jet12)) EndpointDet.row12 = true ∧
    accepts SourceBox.row12 (invalidValue jet12) EndpointDet.row12 = false ∧
    EndpointDet.refines (result SourceBox.row31 (invalidValue jet31)) EndpointDet.row31 = true ∧
    accepts SourceBox.row31 (invalidValue jet31) EndpointDet.row31 = false := by
  decide +kernel

theorem invalidDerivative :
    EndpointDet.refines (result SourceBox.row12 (invalidMixed jet12)) EndpointDet.row12 = false ∧
    accepts SourceBox.row12 (invalidMixed jet12) EndpointDet.row12 = false ∧
    EndpointDet.refines (result SourceBox.row31 (invalidMixed jet31)) EndpointDet.row31 = false ∧
    accepts SourceBox.row31 (invalidMixed jet31) EndpointDet.row31 = false := by
  decide +kernel

/-- Moving just the upper z derivative by one unit exceeds both target upper bounds. -/
theorem adverse12 :
    let d := result SourceBox.row12 (adverse jet12)
    validJet (adverse jet12) = true ∧
    d.fs.hi = EndpointDet.row12.fs.hi + 1 ∧ d.gz.hi = EndpointDet.row12.gz.hi + 1 ∧
    accepts SourceBox.row12 (adverse jet12) EndpointDet.row12 = false := by
  decide +kernel

theorem adverse31 :
    let d := result SourceBox.row31 (adverse jet31)
    validJet (adverse jet31) = true ∧
    d.fs.hi = EndpointDet.row31.fs.hi + 1 ∧ d.gz.hi = EndpointDet.row31.gz.hi + 1 ∧
    accepts SourceBox.row31 (adverse jet31) EndpointDet.row31 = false := by
  decide +kernel

end Domino.Motif.Eight.Readout
