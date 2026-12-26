module

public import Growth1324.Lower.Analytic.Slope.Packed.Line.EmptyLabel

/-! # Checks of the empty label at the depths, along the line

Kernel evaluation of closed Booleans: three pairs of input vectors against interval
cells, and the five line vectors of `env.nils` against five iterations of `nilGo` using the red root and the line. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det
set_option Elab.async false
set_option maxRecDepth 100000

theorem line_red : LineNil.redIn = true := by decide +kernel

theorem line_in : LineNil.lineIn = true := by decide +kernel

theorem line_nils : LineNil.nilsOk env LineNil.nilA LineNil.nilF LineNil.nilQ = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack
