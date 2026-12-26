import Growth1324.Upper.Check.Payments.Codes.RunsField
import Growth1324.Upper.Check.Production.Fields.CodeTables

/-! The payments of all 23,714 codes in the one common packet: the field `runs` with no premise. -/

namespace RealTables
open PacketJoin (real)

/-- **The field `runs` of `Checks (real Y)`.** -/
theorem code_runs : ∀ i, PayOrig.run (real Y).columns (PacketJoin.labelWord (real Y))
    (PacketJoin.bank (real Y)).graph (PacketJoin.book (real Y)) (PayShard.code i) = true :=
  PayCodes.runs_real codes_placed price_tree

end RealTables
