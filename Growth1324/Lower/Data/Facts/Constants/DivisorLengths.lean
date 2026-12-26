module

public import Growth1324.Lower.Analytic.Slope.Packed.Cells.OtherSites

/-! # Lengths of the constants: the zeros of the two divisors -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
set_option Elab.async false
set_option maxRecDepth 100000

theorem flat_len : flatKit.p = par 19 := samePar_eq (by decide +kernel)
theorem deep_len : deepKit.p = par 1 := samePar_eq (by decide +kernel)

end Domino.Motif.Eight.Arith.Pack
