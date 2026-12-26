import Growth1324.Upper.Check.Rows.Windows.PacketFiles
import Growth1324.Upper.Data.Facts.Rows.Chunks.Part083

/-! Rows 84992 to 86015, window 83 of the windows 0 to 383, for the complete record files. The chunks that the rows were tested
on are compared with those of the files, and the four facts about each row follow. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Facts.Part083
open Growth1324.Upper.Check.Rows.Windows
set_option maxRecDepth 100000

/-- The chunks that these rows read are those of the record files. -/
theorem same_chunks : sameChunks packetFiles (filesOf Rows.Part083.chunks) Rows.Part083.numbers = true := by
  decide +kernel

/-- **Every row from 84992 to 86015** is served, passes both halves and keeps the index law. -/
theorem facts : WindowFacts 83 :=
  window_facts same_chunks (by decide +kernel) Rows.Part083.rows rfl (.inr rfl)

end Growth1324.Upper.Data.RowWindows.Facts.Part083
