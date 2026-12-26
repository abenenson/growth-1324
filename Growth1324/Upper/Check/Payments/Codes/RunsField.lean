import Growth1324.Upper.Check.Payments.Codes.AllCodes
import Growth1324.Upper.Check.Payments.Codes.CommonPacket
import Growth1324.Upper.Check.Payments.Codes.EntriesPresent

/-! All 23714 codes in the common packet. The premises are `Placed` and, at `real Y`, the price tree. -/

namespace PayCodes
variable {Y : PacketJoin.Tables}

/-- **The field `runs` of `Checks` at `real (fill Y)`.** -/
theorem runs_fill (p : Placed Y) : ∀ i, PayOrig.run (RealPacket.X Y).columns
    (PacketJoin.labelWord (RealPacket.X Y)) (PacketJoin.bank (RealPacket.X Y)).graph
    (PacketJoin.book (RealPacket.X Y)) (PayShard.code i) = true :=
  runs p.held all

/-- **The field `runs` of `Checks` at `real Y`.** -/
theorem runs_real (p : Placed Y) (q : Y.price = RealPacket.priceTab) :
    ∀ i, PayOrig.run (PacketJoin.real Y).columns (PacketJoin.labelWord (PacketJoin.real Y))
      (PacketJoin.bank (PacketJoin.real Y)).graph (PacketJoin.book (PacketJoin.real Y))
      (PayShard.code i) = true :=
  runs (p.held_real q) all

end PayCodes
