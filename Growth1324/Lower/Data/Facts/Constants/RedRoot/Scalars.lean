module

public import Growth1324.Lower.Analytic.Slope.Packed.Cells.OtherSites

/-! # Checks at the red root: scalars and the inverse divisor

Kernel evaluation of closed Booleans. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det
set_option Elab.async false
set_option maxRecDepth 100000

theorem red_base : baseOk 19 (rootFrame 19) redKit = true := by decide +kernel

theorem red_inv : redInv 19 redKit = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack
