import Growth1324.Upper.Check.Rows.Windows.PacketFiles
import Growth1324.Upper.Data.Facts.Rows.Chunks.Part164

/-! Rows 167936 to 168959, window 164 of the windows 0 to 383, for the complete record files. The chunks that the rows were tested
on are compared with those of the files, and the four facts about each row follow. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Facts.Part164
open Growth1324.Upper.Check.Rows.Windows
set_option maxRecDepth 100000

/-- The chunks that these rows read are those of the record files. -/
theorem same_chunks : sameChunks packetFiles (filesOf Rows.Part164.chunks) Rows.Part164.numbers = true := by
  decide +kernel

/-- **Every row from 167936 to 168959** is served, passes both halves and keeps the index law. -/
theorem facts : WindowFacts 164 :=
  window_facts same_chunks (by decide +kernel) Rows.Part164.rows rfl (.inr rfl)

end Growth1324.Upper.Data.RowWindows.Facts.Part164
