module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.EmptyLabelStrict

/-! # Check of the value series at the red root: the orders 1 to 14

Kernel evaluation of one closed Boolean in strict arithmetic. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Nil
open Det Strict
set_option Elab.async false
set_option maxRecDepth 100000

theorem red_orders_low : ordersS rootC redL 0 14 = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack.Nil
