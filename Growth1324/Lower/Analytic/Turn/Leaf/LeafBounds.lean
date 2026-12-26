module

public import Growth1324.Lower.Analytic.Turn.Leaf.LeafTwelvePlaces
public import Growth1324.Lower.Analytic.Turn.Leaf.LeafThirtyOnePlaces

/-! # Stationary checks from four predecessor jets -/
@[expose] public section
namespace Domino.Motif.Eight.LeafTop
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

variable {x : Point}

theorem wideKernel (hx : x ∈ wide) (h : PriorFacts x prior12) :
    Spatial.Tracks x Readout.jet12 Short.explicitK := by
  rw [← int12]
  exact assembleSound (fits12 hx) (solved12 hx) (sources12 hx).2 h

theorem seedKernel (hx : x ∈ seed) (h : PriorFacts x prior31) :
    Spatial.Tracks x Readout.jet31 Short.explicitK := by
  rw [← int31]
  exact assembleSound (fits31 hx) (solved31 hx) (sources31 hx).2 h

theorem domainChecks (w : ∀ x ∈ wide, PriorFacts x prior12)
    (s : ∀ x ∈ seed, PriorFacts x prior31) :
    (∀ y ∈ wide, part false G y < -1/20) ∧
    (∀ y ∈ wide, |M y| < 1/10^10) ∧ ∀ y ∈ seed, |M y| < 1/10^29 := by
  exact Readout.domainChecks (fun y hy ↦ wideKernel hy (w y hy))
    (fun y hy ↦ seedKernel hy (s y hy))

theorem pointChecks (wl : PriorFacts wideLo prior12) (wh : PriorFacts wideHi prior12)
    (sl : PriorFacts seedLo prior31) (sh : PriorFacts seedHi prior31) :
    (∀ y ∈ wide, part false G y < -1/20) ∧
    (∀ y ∈ wide, |M y| < 1/10^10) ∧ ∀ y ∈ seed, |M y| < 1/10^29 := by
  exact Readout.pointChecks (wideKernel wideEnds.1 wl) (wideKernel wideEnds.2 wh)
    (seedKernel seedEnds.1 sl) (seedKernel seedEnds.2 sh)

end Domino.Motif.Eight.LeafTop
