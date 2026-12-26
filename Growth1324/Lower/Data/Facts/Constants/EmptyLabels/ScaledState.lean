module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.EmptyLabelStrict

/-! # Check at the red root: the full state times the size

Kernel evaluation of one closed Boolean in strict arithmetic. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Nil
set_option Elab.async false
set_option maxRecDepth 100000

theorem red_state : redTOk = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack.Nil
