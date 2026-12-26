module

public import Growth1324.Lower.Analytic.Turn.Leaf.KernelBounds

/-! # Seed residual and wide spatial bounds for independent chords -/
@[expose] public section
namespace Domino.Motif.Eight.ChordSigns
open Station
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

/-- The value of the second stationary equation read from the seed enclosure. -/
theorem seedRead :
    Readout.jet31.v + SourceBox.row31.s * (Compact.Cell.one + SourceBox.row31.s) *
      Readout.jet31.s = ⟨-30, 18, true⟩ := by
  decide +kernel

/-- The seed covers all times in the window. The value need not vanish. -/
theorem seedResidual {x : Point} (hx : x ∈ seed) :
    -30 / 10^31 ≤ G x ∧ G x ≤ 18 / 10^31 := by
  have fit := SourceBox.fits31 hx
  have k := JetExpr.seedJet hx
  have b := k.val.add ((fit.s.mul (Spatial.oneBound.add fit.s)).mul (k.first true))
  change Spatial.Bound (Readout.jet31.v + SourceBox.row31.s *
    (Compact.Cell.one + SourceBox.row31.s) * Readout.jet31.s) (secondEq Short.explicitK x) at b
  rw [seedRead, ← (Short.equations fit.region).2.eq_of_nhds] at b
  have e := b.mem
  norm_num [Compact.Cell.Holds, Compact.scale] at e
  constructor <;> linarith only [e.1, e.2]

/-- Two independent components of the gradient on the entire wide box. -/
theorem gradient {x : Point} (hx : x ∈ wide) :
    1029/1000 ≤ part true G x ∧ part true G x ≤ 1030/1000 ∧
    -293/1000 ≤ part false G x ∧ part false G x ≤ -292/1000 := by
  have e := Readout.enclose (SourceBox.fits12 hx) Readout.accepted12 (JetExpr.wideJet hx)
  have s := e.gs.mem
  have z := e.gz.mem
  norm_num [Compact.Cell.Holds, Compact.scale, EndpointDet.row12] at s z
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [s.1, s.2, z.1, z.2]

/-- Using the z slot in place of s, or raising the proposed lower endpoint by one unit, breaks the cell equality. -/
theorem readControls :
    Readout.jet31.v + SourceBox.row31.s * (Compact.Cell.one + SourceBox.row31.s) *
      Readout.jet31.z ≠ ⟨-30, 18, true⟩ ∧
    Readout.jet31.v + SourceBox.row31.s * (Compact.Cell.one + SourceBox.row31.s) *
      Readout.jet31.s ≠ ⟨-29, 18, true⟩ := by
  decide +kernel

end Domino.Motif.Eight.ChordSigns
