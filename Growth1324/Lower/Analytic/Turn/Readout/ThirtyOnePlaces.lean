module

public import Growth1324.Lower.Analytic.Turn.Readout.GuardedRead

/-! # Final stationary readout at 31 decimal places -/
@[expose] public section
namespace Domino.Motif.Eight.Readout
open Station Spatial
set_option maxHeartbeats 500000

/-- Candidate value, s, z, ss, shared mixed and zz entries. -/
def jet31 : Spatial.Jet 31 :=
  ⟨⟨-2498267448265021161772048420831, -2498267448265021161772048420799, true⟩,
   ⟨3445254996861719521209428849721, 3445254996861719521209428849740, true⟩,
   ⟨-3925477876562070531824334030453, -3925477876562070531824334030418, true⟩,
   ⟨58540471398365142042334184480, 58540471398365142042334184494, true⟩,
   ⟨1373358142562875111021554250864, 1373358142562875111021554250886, true⟩,
   ⟨1150012247276018353210499576097, 1150012247276018353210499576134, true⟩⟩

theorem accepted31 : accepts SourceBox.row31 jet31 EndpointDet.row31 = true := by
  decide +kernel

theorem refines31 :
    EndpointDet.refines (Spatial.read SourceBox.row31.s SourceBox.row31.t
      (SourceBox.wt 31 7265) jet31) EndpointDet.row31 = true := by
  exact refinement accepted31

theorem exact31 : result SourceBox.row31 jet31 = EndpointDet.row31 := by
  rfl

end Domino.Motif.Eight.Readout
