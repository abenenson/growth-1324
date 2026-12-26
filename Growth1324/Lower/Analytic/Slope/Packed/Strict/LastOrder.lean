module

public import Growth1324.Lower.Analytic.Slope.Packed.Strict.SiteFrame
public import Growth1324.Lower.Data.Slope.MarkerIntegers

/-! # Order 18 of the value series, in strict arithmetic

One kernel evaluation. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Strict
open Det Forest
set_option Elab.async false
set_option maxRecDepth 100000

theorem order17 : orderS scaleData.flat.cell 17 Pack.jetL = true := by decide +kernel

end Domino.Motif.Eight.Arith.Strict
