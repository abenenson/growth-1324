import Growth1324.Upper.Check.Rows.Windows.PacketFiles
import Growth1324.Upper.Data.Facts.Rows.Chunks.Part170

/-! Rows 174080 to 175103, window 170 of the windows 0 to 383, for the complete record files. The chunks that the rows were tested
on are compared with those of the files, and the four facts about each row follow. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Facts.Part170
open Growth1324.Upper.Check.Rows.Windows
set_option maxRecDepth 100000

/-- The chunks that these rows read are those of the record files. -/
theorem same_chunks : sameChunks packetFiles (filesOf Rows.Part170.chunks) Rows.Part170.numbers = true := by
  decide +kernel

/-- **Every row from 174080 to 175103** is served, passes both halves and keeps the index law. -/
theorem facts : WindowFacts 170 :=
  window_facts same_chunks (by decide +kernel) Rows.Part170.rows rfl (.inr rfl)

end Growth1324.Upper.Data.RowWindows.Facts.Part170
