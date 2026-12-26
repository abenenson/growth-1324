module

public import Growth1324.Lower.Analytic.Turn.Readout.TwelvePlaces
public import Growth1324.Lower.Analytic.Turn.Readout.ThirtyOnePlaces

/-! # Stationary bounds conditional on the two literal kernel jets -/
@[expose] public section
namespace Domino.Motif.Eight.Readout
open Station Spatial
set_option maxHeartbeats 500000

theorem four
    (wl : Spatial.Tracks wideLo jet12 Short.explicitK)
    (wh : Spatial.Tracks wideHi jet12 Short.explicitK)
    (sl : Spatial.Tracks seedLo jet31 Short.explicitK)
    (sh : Spatial.Tracks seedHi jet31 Short.explicitK) :
    Spatial.Encloses wideLo EndpointDet.row12 ∧ Spatial.Encloses wideHi EndpointDet.row12 ∧
    Spatial.Encloses seedLo EndpointDet.row31 ∧ Spatial.Encloses seedHi EndpointDet.row31 := by
  obtain ⟨a, b, c, d⟩ := SourceBox.corners
  exact ⟨enclose a accepted12 wl, enclose b accepted12 wh,
    enclose c accepted31 sl, enclose d accepted31 sh⟩

/-- Only the four named points need kernel bounds. -/
theorem pointChecks
    (wl : Spatial.Tracks wideLo jet12 Short.explicitK)
    (wh : Spatial.Tracks wideHi jet12 Short.explicitK)
    (sl : Spatial.Tracks seedLo jet31 Short.explicitK)
    (sh : Spatial.Tracks seedHi jet31 Short.explicitK) :
    (∀ x ∈ wide, part false G x < -1/20) ∧
    (∀ x ∈ wide, |M x| < 1/10^10) ∧ ∀ x ∈ seed, |M x| < 1/10^29 := by
  obtain ⟨a, b, c, d⟩ := four wl wh sl sh
  exact EndpointDet.checks a b c d
/-- Kernel jet bounds throughout `wide` and `seed` give the vertical bound on `wide` and the two reduced slope bounds by restriction to the four corners. -/
theorem domainChecks
    (w : ∀ x ∈ wide, Spatial.Tracks x jet12 Short.explicitK)
    (s : ∀ x ∈ seed, Spatial.Tracks x jet31 Short.explicitK) :
    (∀ x ∈ wide, part false G x < -1/20) ∧
    (∀ x ∈ wide, |M x| < 1/10^10) ∧ ∀ x ∈ seed, |M x| < 1/10^29 := by
  exact pointChecks (w _ wideEnds.1) (w _ wideEnds.2) (s _ seedEnds.1) (s _ seedEnds.2)

end Domino.Motif.Eight.Readout
