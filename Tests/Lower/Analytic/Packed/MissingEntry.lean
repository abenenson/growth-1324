module

public import Tests.Lower.Analytic.Packed.RefusedKits

/-! # Control: a missing entry of `last` is refused in each of the three kits

Requires `autoImplicit = false`. Kernel evaluation of one closed Boolean. It ends at the missing entry, before any series
of an entry is computed. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det
set_option Elab.async false
set_option maxRecDepth 100000

theorem entry_refused : (lastOk 19 (rootFrame 19) (shortened redKit) || (lastOk 19 flatF (shortened flatKit) ||
    lastOk 1 deepF (shortened deepKit))) = false := by decide +kernel

end Domino.Motif.Eight.Arith.Pack
