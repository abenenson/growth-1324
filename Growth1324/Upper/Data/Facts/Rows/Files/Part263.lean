import Growth1324.Upper.Check.Rows.Windows.PacketFiles
import Growth1324.Upper.Data.Facts.Rows.Chunks.Part263

/-! Rows 269312 to 270335, window 263 of the windows 0 to 383, for the complete record files. The chunks that the rows were tested
on are compared with those of the files, and the four facts about each row follow. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Facts.Part263
open Growth1324.Upper.Check.Rows.Windows
set_option maxRecDepth 100000

/-- The chunks that these rows read are those of the record files. -/
theorem same_chunks : sameChunks packetFiles (filesOf Rows.Part263.chunks) Rows.Part263.numbers = true := by
  decide +kernel

/-- **Every row from 269312 to 270335** is served, passes both halves and keeps the index law. -/
theorem facts : WindowFacts 263 :=
  window_facts same_chunks (by decide +kernel) Rows.Part263.rows rfl (.inr rfl)

end Growth1324.Upper.Data.RowWindows.Facts.Part263
