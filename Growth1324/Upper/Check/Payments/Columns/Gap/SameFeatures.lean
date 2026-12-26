import Growth1324.Upper.Data.Facts.Payments.GapSame.Part000
import Growth1324.Upper.Data.Facts.Payments.GapSame.Part001
import Growth1324.Upper.Data.Facts.Payments.GapSame.Part002
import Growth1324.Upper.Data.Facts.Payments.GapSame.Part003
import Growth1324.Upper.Data.Facts.Payments.GapSame.Part004
import Growth1324.Upper.Data.Facts.Payments.GapSame.Part005
import Growth1324.Upper.Data.Facts.Payments.GapSame.Part006
import Growth1324.Upper.Data.Facts.Payments.GapSame.Part007
import Growth1324.Upper.Data.Facts.Payments.GapSame.Part008

/-! The feature rows of `Growth1324.Upper.Data.Payments.Columns.Gap` are the rows of the feature
bank of the packet, at all 16,796 sites. -/

namespace GapColumns
open GapRow

theorem short0 : short 190650 Tables.phiPart0 = true := by decide +kernel
theorem short1 : short 190650 Tables.phiPart1 = true := by decide +kernel

theorem fields (i : Fin 16796) :
    GapReal.row i = (List.range 26).map fun j => P9Leaf.field 44 features (26*i.val+j) :=
  (equal0.append <| equal1.append <| equal2.append <| equal3.append <| equal4.append <|
    equal5.append <| equal6.append <| equal7.append equal8) i (Nat.zero_le _) (by omega)

/-- **The feature rows that the row checks read are the rows of the packet.** -/
theorem row_eq (i : Fin 16796) : GapReal.row i = TableCodec.natRow Tables.phi 26 i.val := by
  rw [fields,TableCodec.natRow]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  have hi := i.isLt
  exact (bank_nat short0 short1 (by omega : 26*i.val+j < 436696) (by omega)).symm

/-- Every feature row is stored. -/
theorem row_stored (i : Fin 16796) : (find GapReal.rowT 15 i.val).isSome = true := by
  refine record_of_entry (j := 0) ?_
  change ((GapReal.row i)[0]?).isSome = true
  rw [fields]
  rfl

end GapColumns
