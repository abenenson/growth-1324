module

public import Growth1324.Lower.Analytic.Turn.Graph.FirstCrossing
public import Growth1324.Lower.Analytic.Crossing.TargetTest

/-! # The frozen response at a single certified first crossing -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

variable {f : ℝ → Point} {w D : ℝ}

/-- Two candidates on the same trajectory must agree, since each excludes
an earlier stationary marker. -/
theorem FirstCrossing.unique {v E : ℝ} (a : FirstCrossing f w D) (b : FirstCrossing f v E) :
    w = v ∧ D = E := by
  have eq : w = v := by
    rcases lt_trichotomy w v with l|e|r
    · exact False.elim ((b.first.1 w ⟨a.turn.pos,l⟩).ne' a.first.2)
    · exact e
    exact False.elim ((a.first.1 v ⟨b.turn.pos,r⟩).ne' b.first.2)
  subst v
  exact ⟨rfl,a.tangent.2.symm.trans b.tangent.2⟩

/-- Select the trajectory and its tangent before choosing any frozen law. -/
structure Witness where
  curve : ℝ → Point
  marker : ℝ
  slope : ℝ
  cert : FirstCrossing curve marker slope

theorem hasWitness : Nonempty Witness := by
  obtain ⟨g,r,d,c⟩ := firstCrossing
  exact ⟨⟨g,r,d,c⟩⟩

def actual : Witness := Classical.choice hasWitness

def Witness.point (a : Witness) : Point :=
  (a.marker,size8 a.curve a.marker,value8 a.curve a.marker)
/-- At a witness's point in `wide`, the turn, off-site condition, speed equation, size bound and vanishing reduced slope hold together. -/
theorem Witness.facts (a : Witness) :
    a.marker ∈ Ioo left right ∧ a.point ∈ wide ∧ a.curve a.marker = a.point ∧
    Turn (size8 a.curve) (value8 a.curve) a.marker a.slope ∧
    OffSite a.marker a.point.2.1 a.point.2.2 ∧ speed8 a.point 0 a.slope ∧
    crossingSize a.point.2.1 ∧ M a.point = 0 := by
  have h := a.cert
  have e : a.curve a.marker = a.point := h.track.sec.coords (markerRange h.band)
  exact ⟨h.marker,h.widePoint,e,h.turn,h.off,e ▸ h.speed,h.size,e ▸ h.reducedZero⟩

variable {m : Menu} (law : Frozen m) {z b : ℝ}

/-- The endpoint data come from the very turn used by the signed response. -/
theorem FirstCrossing.heavy (h : FirstCrossing f w D)
    (hz : 0 < z) (hb : b < law.baseline z (size8 f w))
    (pos : 0 < endpointSlope law b w (size8 f w) (value8 f w) D) :
    ¬ law.Small z := by
  exact h.turn.heavy_frozen law b h.off hz hb pos

/-- Only three scalar tests remain for an arbitrary frozen law. -/
theorem heavyAtActual (hz : 0 < z) (hb : b < law.baseline z actual.point.2.1)
    (pos : 0 < endpointSlope law b actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope) :
    ¬ law.Small z := by
  exact actual.cert.heavy law hz hb pos

/-- For the debited reciprocal specialization, the sign of the slope is a premise. -/
theorem reciprocalAtActual
    (pos : 0 < endpointSlope law (beta8 law actual.point.2.1)
      actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope) :
    ¬ law.Small reciprocal8 := by
  exact heavyAtActual law (by norm_num [reciprocal8]) (beta8_strict law _) pos

end
end Domino.Motif.Eight.Trajectory
