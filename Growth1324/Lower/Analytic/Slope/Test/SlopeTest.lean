module

public import Growth1324.Lower.Check.SplitLaw
public import Growth1324.Lower.Analytic.Slope.Test.FiniteTest

/-! # The analytic half: a positive slope forces a large sum

The generating series of the law is followed along a stationary curve to its first
turn. If the endpoint slope there is positive, some finite sum at a fixed pair of
sizes exceeds four. `heavy_of_slope` states this for any proof of positivity.
`SlopeTest` packages the version whose last step is one Boolean test on integer
cells. -/
@[expose] public section
namespace Av1324
open Domino Domino.Motif Domino.Motif.Eight Domino.Motif.Eight.Trajectory
noncomputable section

theorem reciprocal_eq : reciprocal8 = growthTarget⁻¹ := by
  norm_num [reciprocal8, growthTarget]

variable {m : Menu} {law : Frozen m}

/-- The `heavy` field of `SplitLaw` from a positive endpoint slope. -/
theorem heavy_of_slope
    (pos : 0 < endpointSlope law (beta8 law actual.point.2.1)
      actual.point.1 actual.point.2.1 actual.point.2.2 actual.slope) :
    ¬ law.Small growthTarget⁻¹ := by
  rw [← reciprocal_eq]
  exact reciprocalAtActual law pos

/-- Integer rates for the law, directed cells for the source terms, and one accepted
Boolean test. -/
structure SlopeTest {m : Menu} (law : Frozen m) where
  rates : Ticks
  source : SourceData
  binds : Binds law rates
  facts : SourceFacts m rates source
  accepted : testTicks m rates source = true

/-- The `heavy` field of `SplitLaw` from an accepted test. -/
theorem SlopeTest.heavy (s : SlopeTest law) : ¬ law.Small growthTarget⁻¹ :=
  heavy_of_slope (tickPositive s.binds s.facts s.accepted)

end
end Av1324
