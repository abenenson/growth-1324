module

public import Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.RecordTables

/-! # The Boolean of one label at the fixed length

The evaluator does not notice a length that is too short: no flag is set. So the bound
on the vertices belongs to the Boolean of the label. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Stored
open Checker.Direct.Cuts (nodes)
noncomputable section

/-- One label at the fixed length, with the bound that `rec_sound` asks for. -/
def fullOk (u : Forest) (r : Rec) : Bool := Nat.ble (nodes u) 18 && recOk env u r

end
end Domino.Motif.Eight.Arith.Pack.Stored
