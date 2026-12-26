module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.EmptyLabelStrict

/-! # Check of the value series at the red root: the orders 15 to 18

Kernel evaluation of one closed Boolean in strict arithmetic. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Nil
open Det Strict
set_option Elab.async false
set_option maxRecDepth 100000

theorem red_orders_high : ordersS rootC redL 14 4 = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack.Nil
