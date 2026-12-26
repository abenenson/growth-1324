module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.EmptyLabelStrict

/-! # Check of the packed steps over the depths 0 to 4

Kernel evaluation of one closed Boolean: the second site, whose series have length 1,
and the packed steps from literal cells to the list `env.nils`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Nil
set_option Elab.async false
set_option maxRecDepth 100000

theorem red_rest : redRest = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack.Nil
