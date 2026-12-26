import Growth1324.Upper.Check.Production.Join.PacketTables
import Growth1324.Upper.Check.Rows.Windows.AllRows

/-! The row windows at the one common packet.

The windows speak of `packetFiles`, which takes each record file from its own table module. The packet
takes the same nine trees with the same sizes from `recordTrees`. Both are equal by definition. The
facts of the 384 windows are the only premise here, and `ends_stored` has none. -/

namespace RealTables
open PacketJoin (real)
open Growth1324.Upper.Check.Rows.Windows
  (FirstWindows packetFiles packet_ends rows_of_windows law_of_windows)

/-- The record files of the packet are those that the windows read. -/
theorem windows_files : (real Y).files = packetFiles :=
  real_files.trans (show T.files = packetFiles from rfl)

/-- The field `rows` of `Open`, from the windows. -/
theorem rows_from_windows (w : FirstWindows 384) :
    ∀ b, b < 392348 → _root_.Decode.rowOK (real Y).files b = true := fun b h =>
  (congrArg (fun F => _root_.Decode.rowOK F b) windows_files).trans (rows_of_windows w b h)

/-- The field `law` of `Elsewhere`, from the windows. -/
theorem law_from_windows (w : FirstWindows 384) :
    ∀ b, b < 392348 → _root_.Decode.law (real Y).files b = true := fun b h =>
  (congrArg (fun F => _root_.Decode.law F b) windows_files).trans (law_of_windows w b h)

/-- The field `ends` of `Elsewhere`. It needs no window. -/
theorem ends_stored : _root_.Decode.ends (real Y).files = true :=
  (congrArg (fun F => _root_.Decode.ends F) windows_files).trans packet_ends

end RealTables
