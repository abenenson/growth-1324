import Growth1324.Upper.Check.Rows.Windows.PacketFiles
import Growth1324.Upper.Data.Facts.Rows.Chunks.Part064

/-! Rows 65536 to 66559, window 64 of the windows 0 to 383, for the complete record files. The chunks that the rows were tested
on are compared with those of the files, and the four facts about each row follow. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Facts.Part064
open Growth1324.Upper.Check.Rows.Windows
set_option maxRecDepth 100000

/-- The chunks that these rows read are those of the record files. -/
theorem same_chunks : sameChunks packetFiles (filesOf Rows.Part064.chunks) Rows.Part064.numbers = true := by
  decide +kernel

/-- **Every row from 65536 to 66559** is served, passes both halves and keeps the index law. -/
theorem facts : WindowFacts 64 :=
  window_facts same_chunks (by decide +kernel) Rows.Part064.rows rfl (.inr rfl)

end Growth1324.Upper.Data.RowWindows.Facts.Part064
