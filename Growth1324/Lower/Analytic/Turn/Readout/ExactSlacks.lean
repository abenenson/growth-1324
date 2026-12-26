module

public import Growth1324.Lower.Analytic.Turn.Readout.ScaledDeterminant

/-! # Exact endpoint slacks on two decimal grids -/
@[expose] public section
namespace Domino.Motif.Eight.EndpointDet
open Station Spatial
set_option maxHeartbeats 500000

/-- Candidate boxes in the order F_s, F_z, G_s, G_z. -/
def row12 : Spatial.Output 12 :=
  ⟨⟨-196950197982, -196950197935, true⟩,
   ⟨56061732352, 56061732370, true⟩,
   ⟨1029200146397, 1029200146472, true⟩,
   ⟨-292961082327, -292961082275, true⟩⟩

def row31 : Spatial.Output 31 :=
  ⟨⟨-1969501979612812458345323739711, -1969501979612812458345323739663, true⟩,
   ⟨560617323609110527181488091208, 560617323609110527181488091227, true⟩,
   ⟨10292001464238257147709538088571, 10292001464238257147709538088640, true⟩,
   ⟨-2929610823034870575019758722572, -2929610823034870575019758722520, true⟩⟩

theorem slacks12 :
    vertical row12 = 4859221645500 ∧ low row12 = 7920288104330 ∧ high row12 = 3931114630985 := by
  decide +kernel

theorem slacks31 :
    low row31 = 25568108400024659557624314184276 ∧
    high row31 = 83088010611853907829418275201480 := by
  decide +kernel

theorem accepted12 : acceptTop row12 = true ∧ accept row12 = true := by
  decide +kernel

theorem accepted31 : accept row31 = true := by
  decide +kernel

end Domino.Motif.Eight.EndpointDet
