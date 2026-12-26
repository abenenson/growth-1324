import Growth1324.Upper.Check.Rows.Windows.PacketFiles
import Growth1324.Upper.Data.Facts.Rows.Chunks.Part216

/-! Rows 221184 to 222207, window 216 of the windows 0 to 383, for the complete record files. The chunks that the rows were tested
on are compared with those of the files, and the four facts about each row follow. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Facts.Part216
open Growth1324.Upper.Check.Rows.Windows
set_option maxRecDepth 100000

/-- The chunks that these rows read are those of the record files. -/
theorem same_chunks : sameChunks packetFiles (filesOf Rows.Part216.chunks) Rows.Part216.numbers = true := by
  decide +kernel

/-- **Every row from 221184 to 222207** is served, passes both halves and keeps the index law. -/
theorem facts : WindowFacts 216 :=
  window_facts same_chunks (by decide +kernel) Rows.Part216.rows rfl (.inr rfl)

end Growth1324.Upper.Data.RowWindows.Facts.Part216
