module

public import Growth1324.Lower.Analytic.Slope.Test.RateLogarithms

/-! # A matched depth-one rate check and signed controls -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory
open Station Set
noncomputable section

open Forest Weights
set_option maxHeartbeats 450000
set_option maxRecDepth 2048

def examplePrices : Prices8 8 :=
  ⟨⟨287178441012113497,287178441012113517,true⟩,
   ⟨-16567652609968598,-16567652609968578,true⟩⟩

theorem tollRead :
    ratioGuard 14060974611200000 14020652449510000 = true ∧
    logTicks 14060974611200000 14020652449510000 = examplePrices.toll := by
  decide +kernel

theorem adjustRead :
    ratioGuard 14058645230740000 14060974611200000 = true ∧
    logTicks 14058645230740000 14060974611200000 = examplePrices.adjust := by
  decide +kernel

theorem priceRead {m : Menu} (f : Frozen m)
    (r : f.rate false (node twig nil) 1 = 14058645230740000 / 10^16)
    (t : f.rate true (node twig nil) 1 = 14060974611200000 / 10^16)
    (v : f.rate true twig 1 = 14020652449510000 / 10^16) :
    PricesFit f examplePrices 1 (node twig nil) := by
  constructor
  · rw [chain_codes.2.1,t,v,div_div_div_cancel_right₀ (by norm_num),← tollRead.2]
    simpa only [Int.cast_ofNat] using logSound tollRead.1
  rw [r,t,div_div_div_cancel_right₀ (by norm_num),← adjustRead.2]
  simpa only [Int.cast_ofNat] using logSound adjustRead.1

/-- Unit inputs isolate the signs. These are not claims about the actual event jets. -/
theorem priceControls :
    passes (charge8 examplePrices Compact.Cell.one Compact.Cell.zero) = true ∧
    passes (charge8 examplePrices Compact.Cell.zero Compact.Cell.one) = false ∧
    passes (charge8 examplePrices Compact.Cell.one (⟨0,0,false⟩ : LogCell)) = false ∧
    passes (⟨0,1,true⟩ : LogCell) = false ∧ passes (⟨1,1,true⟩ : LogCell) = true ∧
    passes (⟨2,1,true⟩ : LogCell) = false ∧
    ratioGuard 1 0 = false ∧ ratioGuard (-1) 2 = false ∧
    ratioGuard 5 3 = true ∧ ratioGuard 6 3 = false := by
  decide +kernel

end
end Domino.Motif.Eight.Trajectory
