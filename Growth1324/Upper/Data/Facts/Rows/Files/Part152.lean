import Growth1324.Upper.Check.Rows.Windows.PacketFiles
import Growth1324.Upper.Data.Facts.Rows.Chunks.Part152

/-! Rows 155648 to 156671, window 152 of the windows 0 to 383, for the complete record files. The chunks that the rows were tested
on are compared with those of the files, and the four facts about each row follow. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Facts.Part152
open Growth1324.Upper.Check.Rows.Windows
set_option maxRecDepth 100000

/-- The chunks that these rows read are those of the record files. -/
theorem same_chunks : sameChunks packetFiles (filesOf Rows.Part152.chunks) Rows.Part152.numbers = true := by
  decide +kernel

/-- **Every row from 155648 to 156671** is served, passes both halves and keeps the index law. -/
theorem facts : WindowFacts 152 :=
  window_facts same_chunks (by decide +kernel) Rows.Part152.rows rfl (.inr rfl)

end Growth1324.Upper.Data.RowWindows.Facts.Part152
