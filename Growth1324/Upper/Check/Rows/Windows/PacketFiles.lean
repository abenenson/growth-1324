import Growth1324.Upper.Check.Rows.Windows.RowFacts
import Growth1324.Upper.Data.Rows.Blocks.Table
import Growth1324.Upper.Data.Rows.Gauges.Table
import Growth1324.Upper.Data.Rows.OutputStarts.Table
import Growth1324.Upper.Data.Rows.Outputs.Table
import Growth1324.Upper.Data.Copies.Starts.Table
import Growth1324.Upper.Data.Copies.Records.Table
import Growth1324.Upper.Data.Labels.Values.Table
import Growth1324.Upper.Data.Labels.Copies.Table

/-! The record files of the upper bound, and what one window of 1024 rows says about them.

`packetFiles` joins the eight files of records and the coefficient file. `WindowFacts j` is the unit of the
row test: the four facts about each row of window `j`, for these files and with no other premise. -/
namespace Growth1324.Upper.Check.Rows.Windows
open Growth1324.Upper.Data.Decode
set_option maxRecDepth 100000

/-- **The record files of the upper bound:** 392348 rows with their outputs, copies and labels. -/
noncomputable def packetFiles : _root_.Decode.Files where
  edge := Edges.file
  gauge := Gauges.file
  start := OutputStarts.file
  out := Outputs.file
  cstart := CopyStarts.file
  copy := Copies.file
  label := Labels.file
  labc := LabelFlags.file
  maps := PacketJoin.mapsFile

/-- The files have the record counts and chunk sizes that every window uses. -/
theorem packet_sized : Sized packetFiles where
  n := fun i => match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl
  per := fun i => match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

/-- There are 392348 rows. -/
theorem packet_size : packetFiles.edge.n ≤ 392348 := Nat.le_refl _

/-- Both indexes start at zero and end at the number of stored records. -/
theorem packet_ends : _root_.Decode.ends packetFiles = true := by decide +kernel

/-- **Window `j`:** every row from `1024*j` to `1024*j+1023` that exists has the four facts. -/
def WindowFacts (j : Nat) : Prop :=
  ∀ b, b < 392348 → b/1024 = j → RowFacts packetFiles b

/-- The tests of a window on its own chunks give its facts for the record files. -/
theorem window_facts {s : RecordChunks} {xss : List (List Nat)} {a n j : Nat}
    (same : sameChunks packetFiles (filesOf s) xss = true) (short : xss.length ≤ 8)
    (rows : Upto (rowTest (filesOf s) (pick xss)) a n) (first : a = 1024*j)
    (last : a+n = 392348 ∨ n = 1024) : WindowFacts j := by
  intro b hb e
  exact row_facts (shares_of packet_sized short same) rfl (rows b (by omega) (by omega))

end Growth1324.Upper.Check.Rows.Windows
