module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.EmptyLabelStrict

/-! # Check at the red root: the packed vectors cover their cells

Kernel evaluation of one closed Boolean on literal cells. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Nil
set_option Elab.async false
set_option maxRecDepth 100000

theorem red_covers : redCov = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack.Nil
