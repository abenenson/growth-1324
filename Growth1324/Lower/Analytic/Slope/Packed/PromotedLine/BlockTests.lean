module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.BlockConstants

/-! # Checks of the promoted blocks at the line

Kernel evaluation of closed Booleans over series of length two. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det
set_option Elab.async false
set_option maxRecDepth 100000

/-- The guards of the line in interval arithmetic. `line_safe` is the same statement. -/
theorem prom_safe : lineSafe = true := by decide +kernel

theorem line_pivots : (pinPivot none && pinPivot (some 0)) = true := by decide +kernel

theorem none_cols : colsOk none lineNone = true := by decide +kernel

theorem none_rest : restOk none lineNone = true := by decide +kernel

theorem some_cols : colsOk (some 0) lineSome = true := by decide +kernel

theorem some_rest : restOk (some 0) lineSome = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack
