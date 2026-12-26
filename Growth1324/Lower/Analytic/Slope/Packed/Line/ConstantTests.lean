module

public import Growth1324.Lower.Analytic.Slope.Packed.Line.SiteConstants

/-! # Checks at the line: length, guards, scalars, tests, inverse divisor and the undepthed empty label

Kernel evaluation of closed Booleans over series of length two. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det
set_option Elab.async false
set_option maxRecDepth 100000

theorem line_len : lineKit.p = par 2 := samePar_eq (by decide +kernel)

theorem line_safe : lineSafe = true := by decide +kernel

theorem line_base : baseOk 2 lineF lineKit = true := by decide +kernel

theorem line_tests : (lastOk 2 lineF lineKit && wholeOk 2 lineF lineKit) = true := by decide +kernel

theorem line_rest : (unitOk 2 lineF lineKit && farInv 2 lineF lineKit) = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack
