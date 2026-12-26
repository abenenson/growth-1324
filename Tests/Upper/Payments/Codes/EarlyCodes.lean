import Growth1324.Upper.Data.Facts.Payments.Codes.Part098
import Growth1324.Upper.Data.Facts.Payments.Codes.Part099
import Growth1324.Upper.Check.Payments.Codes.CommonPacket

/-! The client on the codes 18816 to 19199 alone. -/
namespace PayCodes.Early
variable {Y : PacketJoin.Tables}

theorem span : Span 18816 19200 := Part098.span.and Part099.span

theorem runs (p : Placed Y) (i : Fin 23714) (lo : 18816 ≤ i.val) (hi : i.val < 19200) :
    PayOrig.run (RealPacket.X Y).columns (PacketJoin.labelWord (RealPacket.X Y))
      (PacketJoin.bank (RealPacket.X Y)).graph (PacketJoin.book (RealPacket.X Y))
      (PayShard.code i) = true :=
  slice p span i lo hi

end PayCodes.Early
