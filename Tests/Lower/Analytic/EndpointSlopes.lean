module

public import Growth1324.Lower.Analytic.Turn.Readout.EndpointSlopes

/-! # Strict endpoint tests and adverse grid perturbations -/
@[expose] public section
namespace Domino.Motif.Eight.EndpointDet
open Station Spatial
set_option maxHeartbeats 500000

variable {p : ℕ}

def lowerBy (a : Spatial.Output p) (n : ℤ) : Spatial.Output p :=
  {a with fs := {a.fs with lo := a.fs.lo - n}}

def raiseBy (a : Spatial.Output p) (n : ℤ) : Spatial.Output p :=
  {a with fs := {a.fs with hi := a.fs.hi + n}}

/-- The last passing outward step and the next step on each face. -/
theorem boundary12 :
    low (lowerBy row12 27) = 10338881501 ∧ accept (lowerBy row12 27) = true ∧
    low (lowerBy row12 28) < 0 ∧ accept (lowerBy row12 28) = false ∧
    high (raiseBy row12 13) = 122620561410 ∧ accept (raiseBy row12 13) = true ∧
    high (raiseBy row12 14) < 0 ∧ accept (raiseBy row12 14) = false := by
  decide +kernel

theorem boundary31 :
    low (lowerBy row31 8) = 2131221815745694957466244403700 ∧
    accept (lowerBy row31 8) = true ∧ low (lowerBy row31 9) < 0 ∧
    accept (lowerBy row31 9) = false ∧
    high (raiseBy row31 28) = 1058907566877531728865030970920 ∧
    accept (raiseBy row31 28) = true ∧ high (raiseBy row31 29) < 0 ∧
    accept (raiseBy row31 29) = false := by
  decide +kernel

/-- Test data on the hundredths grid. -/
def sample (f b c l u : ℤ) : Spatial.Output 2 :=
  ⟨.constant f, .constant b, .constant c, ⟨l, u, true⟩⟩

theorem thresholds :
    low (sample (-101) 1 1 (-1) (-1)) = 0 ∧ accept (sample (-101) 1 1 (-1) (-1)) = false ∧
    high (sample 99 1 1 (-1) (-1)) = 0 ∧ accept (sample 99 1 1 (-1) (-1)) = false ∧
    vertical (sample 0 1 1 (-5) (-5)) = 0 ∧ acceptTop (sample 0 1 1 (-5) (-5)) = false ∧
    acceptTop (sample 0 1 1 (-6) (-6)) = true := by
  decide +kernel

/-- Swapping the divisor endpoints gives a positive spurious margin on each side. -/
theorem wrongEndpoint :
    let a := sample 98 3 1 (-2) (-1)
    let b := sample (-102) 3 1 (-2) (-1)
    (a.fs.hi - 100) * a.gz.lo - a.fz.hi * a.gs.hi = 1 ∧
    high a = -1 ∧ accept a = false ∧
    b.fz.lo * b.gs.lo - (b.fs.lo + 100) * b.gz.hi = 1 ∧
    low b = -1 ∧ accept b = false := by
  decide +kernel

theorem guards :
    let a := sample 98 1 1 (-1) (-1)
    let b := {a with fz := ⟨-2, -1, true⟩, gs := ⟨-2, -1, true⟩}
    let c := {row12 with fs := {row12.fs with ok := false}}
    let d := {row12 with fs := {row12.fs with lo := row12.fs.hi + 1}}
    (0 < low b ∧ 0 < high b ∧ accept b = false) ∧
    accept (sample 0 0 1 (-1) 0) = false ∧
    accept (sample 0 (-1) 1 (-1) (-1)) = false ∧
    accept (sample 0 1 (-1) (-1) (-1)) = false ∧
    accept (sample 0 0 0 (-1) (-1)) = true ∧
    accept c = false ∧ acceptTop c = false ∧ refines c row12 = false ∧
    accept d = false ∧ acceptTop d = false ∧ refines d row12 = false ∧
    refines row12 (lowerBy row12 1) = true ∧ refines (lowerBy row12 1) row12 = false := by
  decide +kernel

end Domino.Motif.Eight.EndpointDet
