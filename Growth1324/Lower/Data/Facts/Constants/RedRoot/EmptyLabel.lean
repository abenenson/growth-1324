module

public import Growth1324.Lower.Data.Slope.RedShapes

/-! # Check at the red root: the empty label

Kernel evaluation of one closed Boolean. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Stage
open Det
set_option Elab.async false
set_option maxRecDepth 100000

theorem red_unit : unitOk 19 (rootFrame 19) redKit = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack.Stage
