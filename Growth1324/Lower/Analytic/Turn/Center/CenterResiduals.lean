module

public import Growth1324.Lower.Analytic.Turn.Center.CenterKernel

/-! # Two stationary residuals at the exact crossing center -/
@[expose] public section
namespace Domino.Motif.Eight.CenterJet
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

def fc : Grid := ⟨-2,14,true⟩
def gc : Grid := ⟨-5,34,true⟩

theorem residualExact :
    Xc*tc*(Compact.Cell.one+sc)+sc*kernelC.z = fc ∧
    kernelC.v+sc*(Compact.Cell.one+sc)*kernelC.s = gc := by
  decide +kernel

theorem residuals : Bound fc (F Station.center) ∧ Bound gc (G Station.center) := by
  have e := Short.equations region
  have s := coordinates.1
  have b := oneBound.add s
  rw [e.1.eq_of_nhds, e.2.eq_of_nhds, ← residualExact.1, ← residualExact.2]
  exact ⟨((coeffs.1.mul coordinates.2.1).mul b).add (s.mul (tracks.first false)),
    tracks.val.add ((s.mul b).mul (tracks.first true))⟩

/-- At scale 10^42, the two tests permit 10^5 units on either side. -/
def within (a : Grid) := good a && decide (-100000 ≤ a.lo ∧ a.hi ≤ 100000)

theorem small {a : Grid} {y : ℝ} (h : Bound a y) (ok : within a = true) :
    |y| ≤ 1/10^37 := by
  have p : -100000 ≤ a.lo ∧ a.hi ≤ 100000 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  have l : (-100000:ℝ) ≤ a.lo := by exact_mod_cast p.1
  have u : (a.hi:ℝ) ≤ 100000 := by exact_mod_cast p.2
  have L := l.trans h.mem.1
  have U := h.mem.2.trans u
  rw [abs_le]
  norm_num [Compact.scale] at L U ⊢
  constructor <;> linarith only [L,U]

theorem acceptedResiduals : within fc = true ∧ within gc = true := by
  decide +kernel

theorem centerF : |F Station.center| ≤ 1/10^37 := by
  exact small residuals.1 acceptedResiduals.1

theorem centerG : |G Station.center| ≤ 1/10^37 := by
  exact small residuals.2 acceptedResiduals.2

theorem residualControls :
    within ⟨-100000,100000,true⟩ = true ∧
    within {fc with lo := -100001} = false ∧ within {gc with hi := 100001} = false ∧
    within {fc with ok := false} = false ∧ within {gc with hi := -6} = false ∧
    within (Xc*tc*(Compact.Cell.one+sc)+sc*kernelC.s) = false ∧
    within (kernelC.v+sc*(Compact.Cell.one+sc)*kernelC.z) = false := by
  decide +kernel

end Domino.Motif.Eight.CenterJet
