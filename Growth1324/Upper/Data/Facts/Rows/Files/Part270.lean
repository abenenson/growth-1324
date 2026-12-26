import Growth1324.Upper.Check.Rows.Windows.PacketFiles
import Growth1324.Upper.Data.Facts.Rows.Chunks.Part270

/-! Rows 276480 to 277503, window 270 of the windows 0 to 383, for the complete record files. The chunks that the rows were tested
on are compared with those of the files, and the four facts about each row follow. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Facts.Part270
open Growth1324.Upper.Check.Rows.Windows
set_option maxRecDepth 100000

/-- The chunks that these rows read are those of the record files. -/
theorem same_chunks : sameChunks packetFiles (filesOf Rows.Part270.chunks) Rows.Part270.numbers = true := by
  decide +kernel

/-- **Every row from 276480 to 277503** is served, passes both halves and keeps the index law. -/
theorem facts : WindowFacts 270 :=
  window_facts same_chunks (by decide +kernel) Rows.Part270.rows rfl (.inr rfl)

end Growth1324.Upper.Data.RowWindows.Facts.Part270
