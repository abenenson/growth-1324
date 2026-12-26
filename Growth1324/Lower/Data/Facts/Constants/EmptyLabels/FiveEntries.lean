module

public import Growth1324.Lower.Analytic.Slope.Packed.Cells.OtherSites

/-! # The list of the empty labels has five entries

Kernel evaluation of the length of a literal list. No series is computed. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
set_option Elab.async false
set_option maxRecDepth 100000

theorem nils_len : env.nils.length = 5 := by decide +kernel

end Domino.Motif.Eight.Arith.Pack
