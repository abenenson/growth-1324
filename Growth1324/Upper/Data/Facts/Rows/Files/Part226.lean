import Growth1324.Upper.Check.Rows.Windows.PacketFiles
import Growth1324.Upper.Data.Facts.Rows.Chunks.Part226

/-! Rows 231424 to 232447, window 226 of the windows 0 to 383, for the complete record files. The chunks that the rows were tested
on are compared with those of the files, and the four facts about each row follow. -/

set_option autoImplicit false

namespace Growth1324.Upper.Data.RowWindows.Facts.Part226
open Growth1324.Upper.Check.Rows.Windows
set_option maxRecDepth 100000

/-- The chunks that these rows read are those of the record files. -/
theorem same_chunks : sameChunks packetFiles (filesOf Rows.Part226.chunks) Rows.Part226.numbers = true := by
  decide +kernel

/-- **Every row from 231424 to 232447** is served, passes both halves and keeps the index law. -/
theorem facts : WindowFacts 226 :=
  window_facts same_chunks (by decide +kernel) Rows.Part226.rows rfl (.inr rfl)

end Growth1324.Upper.Data.RowWindows.Facts.Part226
