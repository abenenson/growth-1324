module

public import Growth1324.Lower.Data.Slope.UndepthedShapes

/-! # Check at the zero of the undepthed divisor: the small shapes

Kernel evaluation of one closed Boolean. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Stage
open Det
set_option Elab.async false
set_option maxRecDepth 100000

theorem flat_shapes : sameShapes flatF.shapes flatShapes = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack.Stage
