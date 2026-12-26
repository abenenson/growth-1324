module

public import Growth1324.Lower.Analytic.Slope.Packed.Cells.OtherSites

/-! # Checks at the zero of the undepthed divisor: scalars and the inverse divisor

Kernel evaluation of closed Booleans. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det
set_option Elab.async false
set_option maxRecDepth 100000

theorem flat_base : baseOk 19 flatF flatKit = true := by decide +kernel

theorem flat_inv : farInv 19 flatF flatKit = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack
