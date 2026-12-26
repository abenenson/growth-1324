module

public import Growth1324.Lower.Analytic.Slope.Packed.Cells.OtherSites

/-! # Lengths of the constants: the units and the red root -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
set_option Elab.async false
set_option maxRecDepth 100000

theorem one_len : env.one = par 1 := samePar_eq (by decide +kernel)
theorem red_len : redKit.p = par 19 := samePar_eq (by decide +kernel)

end Domino.Motif.Eight.Arith.Pack
