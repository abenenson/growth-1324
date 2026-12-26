module

public import Growth1324.Lower.Analytic.Slope.Packed.Cells.OtherSites

/-! # Checks at the zero of the depthed divisor: the empty label and all tests

Kernel evaluation of closed Booleans, both of order zero. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det
set_option Elab.async false
set_option maxRecDepth 100000

theorem deep_unit : unitOk 1 deepF deepKit = true := by decide +kernel

theorem deep_tests : (lastOk 1 deepF deepKit && wholeOk 1 deepF deepKit) = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack
