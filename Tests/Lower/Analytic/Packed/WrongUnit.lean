module

public import Tests.Lower.Analytic.Packed.RefusedKits

/-! # Control: a constant that is wrong by one unit is refused in each of the three kits

Requires `autoImplicit = false`. Kernel evaluation of one closed Boolean. It ends at the first constant of each kit. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det
set_option Elab.async false
set_option maxRecDepth 100000

theorem unit_refused : (baseOk 19 (rootFrame 19) (lowered redKit) || (baseOk 19 (rootFrame 19) (thinned redKit) ||
    (baseOk 19 flatF (lowered flatKit) || (baseOk 19 flatF (thinned flatKit) ||
      (baseOk 1 deepF (lowered deepKit) || baseOk 1 deepF (thinned deepKit)))))) = false := by decide +kernel

end Domino.Motif.Eight.Arith.Pack
