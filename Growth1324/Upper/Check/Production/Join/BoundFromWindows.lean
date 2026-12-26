import Growth1324.Upper.Check.Production.Join.PacketChecks
import Growth1324.Upper.Check.Production.Join.PacketPresent
import Growth1324.Upper.Check.Production.Fields.WindowRows
import Growth1324.Upper.Check.Production.Fields.ExtraField
import Growth1324.Upper.Check.Payments.Ranges.RangesField
import Growth1324.Upper.Check.Production.Fields.CodePayments
import Growth1324.Upper.Check.Keys.Production.Fields.OnePacket
import Growth1324.Upper.Check.Production.Fields.PaymentColumns

/-! The upper bound and the presence of the packet, each from the facts of the 384 row windows.

Every field of `Open` and of `Elsewhere` is filled here for the one packet `real Y`. The windows are the
only premise of both statements. As long as they are an argument, neither is a result. -/

namespace RealTables
open PacketJoin (real)
open Growth1324.Upper.Check.Rows.Windows (FirstWindows)

/-- The six open inputs of `checks`. Only `rows` uses the windows. -/
theorem open_of_windows (w : FirstWindows 384) : RealTables.Open where
  rows := rows_from_windows w
  pieces := PriceKey.common_supplied
  columns := PacketColumns.columns_ok
  runs := RealTables.code_runs
  extra := extra_of_walks RealTables.walks
  ranges := RealTables.ranges

/-- The three inputs of `present`. Only `law` uses the windows. -/
theorem elsewhere_of_windows (w : FirstWindows 384) : RealTables.Elsewhere where
  law := law_from_windows w
  ends := ends_stored
  codes := codes_here

/-- **The upper bound from its 384 row windows.** -/
theorem bound_of_windows (w : FirstWindows 384) : StanleyWilf.Bound 12 :=
  bound_of_open (open_of_windows w)

/-- **The data that `PacketJoin.Present` lists are stored,** from the same windows. -/
theorem present_of_windows (w : FirstWindows 384) : PacketJoin.Present (real Y) :=
  present (elsewhere_of_windows w)

end RealTables
