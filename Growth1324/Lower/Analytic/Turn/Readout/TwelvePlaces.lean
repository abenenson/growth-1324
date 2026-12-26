module

public import Growth1324.Lower.Analytic.Turn.Readout.GuardedRead

/-! # Final stationary readout at 12 decimal places -/
@[expose] public section
namespace Domino.Motif.Eight.Readout
open Station Spatial
set_option maxHeartbeats 500000

/-- Candidate value, s, z, ss, shared mixed and zz entries. -/
def jet12 : Spatial.Jet 12 :=
  ⟨⟨-249826744840, -249826744801, true⟩,
   ⟨344525499679, 344525499700, true⟩,
   ⟨-392547787670, -392547787638, true⟩,
   ⟨5854047135, 5854047148, true⟩,
   ⟨137335814244, 137335814269, true⟩,
   ⟨115001224711, 115001224746, true⟩⟩

theorem accepted12 : accepts SourceBox.row12 jet12 EndpointDet.row12 = true := by
  decide +kernel

theorem refines12 :
    EndpointDet.refines (Spatial.read SourceBox.row12.s SourceBox.row12.t
      (SourceBox.wt 12 7265) jet12) EndpointDet.row12 = true := by
  exact refinement accepted12

theorem exact12 : result SourceBox.row12 jet12 = EndpointDet.row12 := by
  rfl

end Domino.Motif.Eight.Readout
