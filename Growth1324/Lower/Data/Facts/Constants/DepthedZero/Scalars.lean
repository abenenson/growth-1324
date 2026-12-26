module

public import Growth1324.Lower.Analytic.Slope.Packed.Cells.OtherSites

/-! # Checks at the zero of the depthed divisor: scalars and the inverse divisor

Kernel evaluation of closed Booleans. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det
set_option Elab.async false
set_option maxRecDepth 100000

theorem deep_base : baseOk 1 deepF deepKit = true := by decide +kernel

theorem deep_inv : farInv 1 deepF deepKit = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack
