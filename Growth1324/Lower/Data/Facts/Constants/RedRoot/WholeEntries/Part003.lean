module

public import Growth1324.Lower.Data.Slope.RedShapes

/-! # Check at the red root: the entry 0,1,1,1 of `whole`

Kernel evaluation of one closed Boolean. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Stage
open Det
set_option Elab.async false
set_option maxRecDepth 100000

theorem red_whole5 : wholeLit (rootFrame 19) redShapes redKit ⟨0,1,1,1⟩ = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack.Stage
