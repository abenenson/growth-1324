import Growth1324.Upper.Check.Payments.Columns.Features.PacketColumns
import Growth1324.Upper.Check.Payments.Columns.Gap.PacketColumns
import Growth1324.Upper.Check.Production.Join.PacketReads

/-! All columns of the payment for the one common packet, with no premise.

The statement is the field `columns` of `PacketJoin.Checks` and of `RealTables.Open`. -/

namespace PacketColumns
open PacketJoin (input cache real)
open RealTables (Y)

/-- The 26 free-gap columns of the common packet. -/
theorem gaps (j : Fin 26) : PayShift.column 480 PayPack.gapOffset
    (PaySite.psi (input (real Y)) (cache (real Y))) (real Y).columns.psi j = true :=
  GapColumns.packet_gaps (X := real Y) rfl RealTables.columns_eq rfl j

/-- **The columns, the unit words and the count of the common packet.** -/
theorem columns_ok :
    PaySite.pre (input (real Y)) (cache (real Y)) (real Y).columns = true :=
  FeatureColumns.real_pre RealTables.columns_eq gaps

end PacketColumns
