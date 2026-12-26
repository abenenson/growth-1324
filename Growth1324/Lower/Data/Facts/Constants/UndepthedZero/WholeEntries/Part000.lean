module

public import Growth1324.Lower.Data.Slope.UndepthedShapes

/-! # Check at the zero of the undepthed divisor: the entry 0,1,0,0 of `whole`

Kernel evaluation of one closed Boolean. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Stage
open Det
set_option Elab.async false
set_option maxRecDepth 100000

theorem flat_whole2 : wholeLit flatF flatShapes flatKit ⟨0,1,0,0⟩ = true := by decide +kernel

end Domino.Motif.Eight.Arith.Pack.Stage
